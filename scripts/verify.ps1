param([string]$Result)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath (Split-Path -Parent $PSScriptRoot)
try {
    $target = 'Results'
    if ($Result) {
        $catalogue = Get-Content -LiteralPath 'Results/statements.json' -Raw -Encoding UTF8 | ConvertFrom-Json
        $matchesFound = @($catalogue | Where-Object { $_.label -ceq $Result })
        if ($matchesFound.Count -ne 1) { throw "Unknown manuscript label '$Result'. See Results/README.md." }
        if (-not $matchesFound[0].file) { throw "The paper cites '$Result' as an external theorem." }
        $target = $matchesFound[0].file.Replace('/', '.').Replace('.lean', '')
    }
    & lake build $target
    if ($LASTEXITCODE -ne 0) { throw "Lake failed to build $target." }
} finally {
    Pop-Location
}
