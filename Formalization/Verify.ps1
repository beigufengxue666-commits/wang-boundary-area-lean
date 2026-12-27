# Run with PowerShell 7 from any directory.
[CmdletBinding()]
param(
  [ValidateRange(4,8)][int[]]$Dimensions = @(4,5,6,7,8),
  [switch]$FilesOnly,
  [switch]$Replay
)
$ErrorActionPreference = 'Stop'
if ($FilesOnly -and $Replay) { throw 'Use -FilesOnly or -Replay separately.' }
$names = @{4='Four';5='Five';6='Six';7='Seven';8='Eight'}
$records = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'SHA256SUMS') -Encoding UTF8
function Invoke-AreaCheck {
  param([string[]]$Arguments, [string]$PassPattern = '')
  $result = @(& lake env lean -s 262144 -j 1 -DwarningAsError=true @Arguments 2>&1)
  if ($LASTEXITCODE -ne 0 -or ($result -match 'sorryAx|PANIC|uncaught exception|error:|warning:') -or
      ($PassPattern -and !($result -match $PassPattern))) {
    $result | Select-Object -First 55
    throw "Lean failed in $folder for $Arguments"
  }
  $result | Where-Object { $_ -match '^PASS[.]|depends on axioms|^Axioms of all|^Reading ' }
}
foreach ($n in $Dimensions) {
  $folder = "Dim$n"
  $dir = Join-Path $PSScriptRoot $folder
  $seen = @{}
  foreach ($row in $records) {
    if ($row -notmatch '^([A-F0-9]{64})  (Dim[4-8])/(.+)$') { throw "Malformed checksum entry" }
    if ($Matches[2] -ne $folder) { continue }
    $rel = $Matches[3]
    $expected = $Matches[1]
    if ($seen.ContainsKey($rel)) { throw "Duplicate entry $rel" }
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $dir $rel)).Hash -ne $expected) {
      throw "Checksum mismatch for $folder/$rel"
    }
    $seen[$rel] = $true
  }
  foreach ($f in @('SmoothRigidity.lean','RiemannianArea.lean','CheckRigidity.lean','ReplayRigidity.lean','lean-toolchain','lakefile.toml')) {
    if (!$seen.ContainsKey($f)) { throw "Missing checksum for $folder/$f" }
  }
  Write-Output "$folder passed $($seen.Count) file checks"
  if ($FilesOnly) { continue }
  Push-Location -LiteralPath $dir
  try {
    $libraries = @('BoundaryArea')
    if ($n -ne 4) { $libraries += $names[$n] }
    $targets = @('Mathlib.Geometry.Manifold.Diffeomorph') + $libraries
    foreach ($library in $libraries) {
      $targets += @(Get-ChildItem -LiteralPath $library -File -Filter '*.lean' |
        ForEach-Object { $library + '.' + $_.BaseName })
    }
    & lake build @targets
    if ($LASTEXITCODE -ne 0) { throw "Lake build failed for $folder" }
    foreach ($mod in @('SmoothRigidity','RiemannianArea')) {
      Invoke-AreaCheck -Arguments @('-o',".lake/build/lib/lean/$mod.olean","$mod.lean")
    }
    Invoke-AreaCheck -Arguments @('CheckRigidity.lean') -PassPattern '^PASS[.] Verified dependencies'
    if ($Replay) {
      Invoke-AreaCheck -Arguments @('--run','ReplayRigidity.lean') -PassPattern '^PASS[.] Lean kernel replay for '
    }
  } finally {
    Pop-Location
  }
}
