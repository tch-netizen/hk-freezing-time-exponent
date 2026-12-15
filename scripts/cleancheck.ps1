# Run from AI4math-next. Every invocation creates a separate ignored build tree.
param([ValidateRange(1, 6)][int]$Jobs = 3)
$ErrorActionPreference = 'Stop'
$root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
if ((Get-Location).Path -ne $root -or (Split-Path $root -Leaf) -ne 'AI4math-next') {
    throw 'Run from the project root'
}
$python = (Get-Command python -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
& $python -I -B -u (Join-Path $PSScriptRoot 'cleancheck.py') --jobs $Jobs
if ($LASTEXITCODE -ne 0) { throw "Clean check failed, exit code $LASTEXITCODE" }
