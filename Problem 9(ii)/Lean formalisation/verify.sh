#!/bin/sh
# Use a fresh module directory so local object files cannot mask a source change.
set -eu
cd "$(dirname "$0")"
case "${1-}" in
  "")
    # Fetch only the imports used here, together with their transitive dependencies.
    # shellcheck disable=SC2046
    lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Statements.lean Green9/*.lean | sort -u)
    exec lake env sh ./verify.sh --offline
    ;;
  --offline) : "${LEAN_PATH:?Run in a prepared Lean environment, e.g. lake env}" ;;
  *) echo "Usage: ./verify.sh [--offline]" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
trap 'exit 1' INT TERM HUP
mkdir -p "$out/Green9"
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
lean -DwarningAsError=true -o "$out/Statements.olean" Statements.lean
for module in Basic Records Counts Gap Extremal Scales Model Projection Cells Transfer \
              Dual Chain Regularity Reduction Refinement Tolerance Unweighted Initial \
              Assemble Local Subdivision Templates Budgets FromPartition \
              ProgressionPartition Fourier DualSpectrum SpectralTail Phase \
              LinearPartition OrderTwo Pad Neighborhood Popular Walks CorrelationPairs \
              Extraction RowSelection SliceBound Prune Matrix GraphTerms Mask Greedy \
              Combine Pieces TermCount PieceCosts GraphReduction Obstruction LiftGraph \
              Sumset Fibres Extension Corrections QuadTemplates Offsets QuadOffsets \
              DefectIteration DefectStep QuadControl QuadExceptions PopularDifferences \
              Rectangles Concentration QuadComparison TransposeSelection Holes \
              MixedLists ClusterAdd BoxLinear SimultaneousStep SimultaneousBoxes \
              BoxBudget BoxDilation CompletedAverage PatchBound Patch ShiftCover \
              ShiftAssignment RichRows ThickColumns Retention Completion Thinning \
              CompletedPieces PowerIncrements SimultaneousPowers PhaseCollision \
              RecurrenceChain UniformHits PowerHits MixedFlattening RowFunctions \
              GraphCompletion GraphBoxes Boundary ShiftMean WindowError WindowApprox \
              BoxAverages Freeze LineFlattening Rescale LocalFrequency \
              GraphFrequencies Empirical BoxMarks SampledBoxes BoxApprox SampledApprox \
              GraphSubboxes LocalForm CoverLength ThreeScales StepPartition APFit \
              APAverage APMap APGlue APBlocks APBudget APCells APEmpirical \
              ComplexSeries ParentEnergy JointSpectrum APFourier ShortCorrelation \
              LineCorrelation CorrelationSeries LineSeries LineCombination APLines \
              LocalPadding TruncateSlice PadSlice ComplexExtraction LinePieces \
              LineReplacement PaddedLines LocalLines LocalFamily APLocal APSample \
              APMixture APGraph APNormalize BlockMass CommonCover GraphCover \
              OscillationError LineCover PivotRelation PivotHeight PivotCorrection \
              PivotError PivotDescent PivotChain RateDefs PowerBudget WeylLags \
              WeylDenominator WeylStep ManyLagsCore ManyLags WeylLift WeylInverse \
              DetectKernel DetectCore Detect PowerReturn RateBounds RateMixed \
              RateBoxes RateLines RateFrequencies RateSubboxes RateLocalDefs \
              RateGraphDefs RateBudget RateLocal RateGraph Cost CostSteps CostBudget \
              RateGraphCover RateFinish CostLocal CostMixed CostGraph Conclusion
do
  printf 'Checking Green9.%s\n' "$module"
  lean -DwarningAsError=true -o "$out/Green9/$module.olean" "Green9/$module.lean"
done
lean -DwarningAsError=true -o "$out/Green9.olean" Green9.lean
lean -DwarningAsError=true Audit.lean
lean -DwarningAsError=true --run Replay.lean
