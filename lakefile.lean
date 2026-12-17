import Lake
open Lake DSL

package universalPinning

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "9d581dfff2e41de989072ea63abf3daf69311520"

lean_lib Pinning where
  srcDir := "Pinning"
  globs := #[`Junction.+,
    `ContRegimeI.+,
    `AnalyticCurveCharts,
    `BalancedCanonicalTailChart,
    `BalancedCoreCurveCapture,
    `BalancedEntireSeparatrices,
    `BalancedFrontTailCapture,
    `BalancedMinimizerIsolation,
    `BalancedPinning,
    `BalancedSeparatrixNoncoincidence,
    `BalancedTailIdentification,
    `PaperBranch,
    `PaperCharts,
    `PaperDynamics,
    `PaperHessian,
    `PaperPersistence,
    `PaperReduction,
    `PaperVariational,
    `PinningNoteSpatial,
    `PinningNoteUshikiPathway,
    `PinningNoteVariational,
    `RadoRemovability,
    `ReciprocalTransition,
    `PinningAudit]

@[default_target]
lean_lib Results
