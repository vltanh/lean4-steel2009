module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all DerivedModel.Basic.Absorption
import all DerivedModel.Basic.CollapseOmega
import all DerivedModel.Basic.Constructible
import all DerivedModel.Basic.ExternalSeparation
import all DerivedModel.Basic.FiniteSequences
import all DerivedModel.Basic.ForcedSets
import all DerivedModel.Basic.HCFormulas
import all DerivedModel.Basic.HCStructure
import all DerivedModel.Basic.HCTransfer
import all DerivedModel.Basic.Homogeneous
import all DerivedModel.Basic.SetCodes
import all DerivedModel.Basic.SigmaOne
import all DerivedModel.Basic.SmallGames
import all DerivedModel.Basic.UniformEvaluation
import all DerivedModel.Basic.WadgeHulls
import all DerivedModel.MainResults
import all DerivedModel.MainResultsTransfer
import all DerivedModel.Section2.AbsComplFormula
import all DerivedModel.Section2.Closure
import all DerivedModel.Section2.ClosureMeasures
import all DerivedModel.Section2.ClosureProducts
import all DerivedModel.Section2.ClosureSystems
import all DerivedModel.Section2.Defs
import all DerivedModel.Section2.MartinSolovay
import all DerivedModel.Section2.MartinSolovayLinked
import all DerivedModel.Section2.MartinSolovayRanks
import all DerivedModel.Section2.MartinSolovaySmall
import all DerivedModel.Section2.MartinSolovayTrees
import all DerivedModel.Section2.MartinSolovayWeak
import all DerivedModel.Section2.MeasureLemmas
import all DerivedModel.Section2.Measures
import all DerivedModel.Section2.Proposition2_5
import all DerivedModel.Section2.Proposition2_5Games
import all DerivedModel.Section2.Proposition2_5Trees
import all DerivedModel.Section2.ProvablyDelta
import all DerivedModel.Section2.Regularity
import all DerivedModel.Section2.RegularityArith
import all DerivedModel.Section2.RegularityCategory
import all DerivedModel.Section2.RegularityCode
import all DerivedModel.Section2.RegularityDefs
import all DerivedModel.Section2.RegularityForcing
import all DerivedModel.Section2.RegularityLebesgue
import all DerivedModel.Section2.RegularityMeasure
import all DerivedModel.Section2.Ultrapowers
import all DerivedModel.Section2.WeakHomogeneity
import all DerivedModel.Section2.WeakHomogeneityScheme
import all DerivedModel.Section2.WeakHomogeneityTree
import all DerivedModel.Section3.Closure
import all DerivedModel.Section3.ClosureClopen
import all DerivedModel.Section3.ClosureComb
import all DerivedModel.Section3.ClosureExists
import all DerivedModel.Section3.ClosureExt
import all DerivedModel.Section3.ClosureHom
import all DerivedModel.Section3.ClosureReal
import all DerivedModel.Section3.ClosureRemark
import all DerivedModel.Section3.ClosureTransfer
import all DerivedModel.Section3.ClosureTrees
import all DerivedModel.Section3.ClosureWadge
import all DerivedModel.Section3.ClosureWoodin
import all DerivedModel.Section3.Defs
import all DerivedModel.Section3.MartinSteelFamilies
import all DerivedModel.Section3.Theorem3_1
import all DerivedModel.Section3.Theorem3_1Family
import all DerivedModel.Section3.Theorem3_1Push
import all DerivedModel.Section3.Theorem3_1Systems
import all DerivedModel.Section4.Statements
import all DerivedModel.Section4.Strong
import all DerivedModel.Section4.StrongAbsorb
import all DerivedModel.Section4.StrongAt
import all DerivedModel.Section4.StrongBase
import all DerivedModel.Section4.StrongCardinals
import all DerivedModel.Section4.StrongClass
import all DerivedModel.Section4.StrongCol
import all DerivedModel.Section4.StrongFormulas
import all DerivedModel.Section4.StrongHull
import all DerivedModel.Section4.StrongIter
import all DerivedModel.Section4.StrongLift
import all DerivedModel.Section4.StrongMS
import all DerivedModel.Section4.StrongPairs
import all DerivedModel.Section4.StrongPi2
import all DerivedModel.Section4.StrongPull
import all DerivedModel.Section4.StrongRowbottom
import all DerivedModel.Section4.StrongSig
import all DerivedModel.Section4.StrongStep
import all DerivedModel.Section4.StrongTree
import all DerivedModel.Section4.StrongTypes
import all DerivedModel.Section4.WoodinCollapse
import all DerivedModel.Section4.WoodinCountable
import all DerivedModel.Section4.WoodinGeneric
import all DerivedModel.Section4.WoodinMeasures
import all DerivedModel.Section4.WoodinReduction
import all DerivedModel.Section4.WoodinReflecting
import all DerivedModel.Section4.WoodinSubmodel
import all DerivedModel.Section4.WoodinSums
import all DerivedModel.Section4.WoodinTowers
import all DerivedModel.Section5.Corollary5_6
import all DerivedModel.Section5.Defs
import all DerivedModel.Section5.Homogeneity
import all DerivedModel.Section5.HomogeneityCollapse
import all DerivedModel.Section5.HomogeneityOrdinals
import all DerivedModel.Section5.HomogeneitySmall
import all DerivedModel.Section5.HomogeneitySupport
import all DerivedModel.Section5.HomogeneityTower
import all DerivedModel.Section5.HomogeneityTrees
import all DerivedModel.Section5.LeftmostScale
import all DerivedModel.Section5.NormalUltrafilters
import all DerivedModel.Section5.Shoenfield
import all DerivedModel.Section5.Theorem5_3
import all DerivedModel.Section5.Theorem5_3FixedPoint
import all DerivedModel.Section5.TreeProduction
import all DerivedModel.Section5.TreeProductionAtomic
import all DerivedModel.Section5.TreeProductionBackward
import all DerivedModel.Section5.TreeProductionClub
import all DerivedModel.Section5.TreeProductionCodes
import all DerivedModel.Section5.TreeProductionForcing
import all DerivedModel.Section5.TreeProductionForward
import all DerivedModel.Section5.TreeProductionHulls
import all DerivedModel.Section5.TreeProductionLevy
import all DerivedModel.Section5.TreeProductionLift
import all DerivedModel.Section5.TreeProductionMissed
import all DerivedModel.Section5.TreeProductionNames
import all DerivedModel.Section5.TreeProductionNormal
import all DerivedModel.Section5.TreeProductionReflect
import all DerivedModel.Section5.TreeProductionSearch
import all DerivedModel.Section5.TreeProductionSetForcing
import all DerivedModel.Section5.TreeProductionSigma12
import all DerivedModel.Section5.TreeProductionStages
import all DerivedModel.Section5.TreeProductionTower
import all DerivedModel.Section5.TreeProductionTrees
import all DerivedModel.Section5.TreeProductionUltrapower
import all DerivedModel.Section5.TreeProductionUnion
import all DerivedModel.Section6.AbsolutenessFails
import all DerivedModel.Section6.BaireOrder
import all DerivedModel.Section6.Continuation
import all DerivedModel.Section6.Correctness
import all DerivedModel.Section6.DefinableReals
import all DerivedModel.Section6.Defs
import all DerivedModel.Section6.FlipOrder
import all DerivedModel.Section6.HomWadge
import all DerivedModel.Section6.HullAgreement
import all DerivedModel.Section6.HullSpan
import all DerivedModel.Section6.Indiscernibles
import all DerivedModel.Section6.InnerOrder
import all DerivedModel.Section6.NormalMeasures
import all DerivedModel.Section6.OrderAbsoluteness
import all DerivedModel.Section6.RealCorrectness
import all DerivedModel.Section6.RealOrder
import all DerivedModel.Section6.Remark6_6
import all DerivedModel.Section6.RstarForcing
import all DerivedModel.Section6.SharpDefs
import all DerivedModel.Section6.SharpForcing
import all DerivedModel.Section6.SharpHom
import all DerivedModel.Section6.SharpLevels
import all DerivedModel.Section6.SharpNormal
import all DerivedModel.Section6.SharpTruth
import all DerivedModel.Section6.Statements
import all DerivedModel.Section6.Stretch
import all DerivedModel.Section6.TowerHom
import all DerivedModel.Section6.TowerHullPoints
import all DerivedModel.Section6.UniversalFormula
import all DerivedModel.Section7.ADPlusGames
import all DerivedModel.Section7.ADPlusHomLt
import all DerivedModel.Section7.ADPlusMeasure
import all DerivedModel.Section7.ADPlusPeriodicity
import all DerivedModel.Section7.ADPlusSuslin
import all DerivedModel.Section7.ADPlusTransfer
import all DerivedModel.Section7.Capturing
import all DerivedModel.Section7.Defs
import all DerivedModel.Section7.Footnote7
import all DerivedModel.Section7.GenericUltrapower
import all DerivedModel.Section7.Homstar
import all DerivedModel.Section7.HomstarScales
import all DerivedModel.Section7.Lemma7_4
import all DerivedModel.Section7.Lemma7_4Case1
import all DerivedModel.Section7.Lemma7_4Case2
import all DerivedModel.Section7.Lemma7_4Claim
import all DerivedModel.Section7.Lemma7_4Claim3
import all DerivedModel.Section7.Lemma7_4Claim4
import all DerivedModel.Section7.Lemma7_4Collapse
import all DerivedModel.Section7.Lemma7_4Compare
import all DerivedModel.Section7.Lemma7_4Initial
import all DerivedModel.Section7.Lemma7_4Models
import all DerivedModel.Section7.Lemma7_4Production
import all DerivedModel.Section7.Lemma7_4Rank
import all DerivedModel.Section7.Lemma7_4Sharp
import all DerivedModel.Section7.Lemma7_4Span
import all DerivedModel.Section7.Lemma7_4Star
import all DerivedModel.Section7.Lemma7_4Wadge
import all DerivedModel.Section7.Lemma7_4Witness
import all DerivedModel.Section7.Lemma7_6
import all DerivedModel.Section7.Lemma7_6Clauses
import all DerivedModel.Section7.Lemma7_6Defs
import all DerivedModel.Section7.Lemma7_6Homstar
import all DerivedModel.Section7.Lemma7_6Hull
import all DerivedModel.Section7.Lemma7_6Matching
import all DerivedModel.Section7.Lemma7_6Solution
import all DerivedModel.Section7.Lemma7_6Stages
import all DerivedModel.Section7.Lemma7_6System
import all DerivedModel.Section7.Lemma7_6Systems
import all DerivedModel.Section7.Lemma7_6Transfer
import all DerivedModel.Section7.Lemma7_6Ultrafilter
import all DerivedModel.Section7.Lemma7_6Values
import all DerivedModel.Section7.Reflection
import all DerivedModel.Section7.ReflectionCodes
import all DerivedModel.Section7.ReflectionDecided
import all DerivedModel.Section7.ReflectionDefinability
import all DerivedModel.Section7.ReflectionElementary
import all DerivedModel.Section7.ReflectionHomogeneity
import all DerivedModel.Section7.ReflectionParameters
import all DerivedModel.Section7.ReflectionStages
import all DerivedModel.Section7.ReflectionSwaps
import all DerivedModel.Section7.Rstar
import all DerivedModel.Section7.SymmetricExtensions
import all DerivedModel.Section7.SymmetricHull
import all DerivedModel.Section7.SymmetricMatching
import all DerivedModel.Section7.Theorem7_1
import all DerivedModel.Section7.Theorem7_1ADPlus
import all DerivedModel.Section7.Theorem7_1Borel
import all DerivedModel.Section7.Theorem7_1Codes
import all DerivedModel.Section7.Theorem7_1Converse
import all DerivedModel.Section7.Theorem7_1Determinacy
import all DerivedModel.Section7.Theorem7_1Homstar
import all DerivedModel.Section7.Theorem7_1OrdDet
import all DerivedModel.Section7.Theorem7_2
import all DerivedModel.Section7.Theorem7_2Choice
import all DerivedModel.Section7.Theorem7_2Homstar
import all DerivedModel.Section7.Theorem7_2Inner
import all DerivedModel.Section7.Theorem7_2Model
import all DerivedModel.Section7.Theorem7_2Norms
import all DerivedModel.Section7.Theorem7_2Omega1
import all DerivedModel.Section7.Theorem7_2Singular
import all DerivedModel.Section7.Theorem7_2Suslin
import all DerivedModel.Section7.Theorem7_2SuslinTop
import all DerivedModel.Section7.Theorem7_2Tower
import all DerivedModel.Section8.Defs
import all DerivedModel.Section8.Lemma8_2
import all DerivedModel.Section8.Lemma8_2Basis
import all DerivedModel.Section8.Lemma8_2Counterexample
import all DerivedModel.Section8.Lemma8_2CounterexampleDerived
import all DerivedModel.Section8.Lemma8_2Formulas
import all DerivedModel.Section8.Lemma8_2Model
import all DerivedModel.Section8.Lemma8_2RealParameters
import all DerivedModel.Section8.Lemma8_2Tree
import all DerivedModel.Section8.Lemma8_2Union
import all DerivedModel.Section8.Lemma8_3
import all DerivedModel.Section8.Lemma8_3ADPlus
import all DerivedModel.Section8.Lemma8_3Levels
import all DerivedModel.Section8.Lemma8_3OmegaLevel
import all DerivedModel.Section8.Lemma8_3Scale
import all DerivedModel.Section8.Lemma8_3ScaleTree
import all DerivedModel.Section8.Lemma8_3Trees
import all DerivedModel.Section8.Lemma8_3Wadge
import all DerivedModel.Section8.Lemma8_8
import all DerivedModel.Section8.Lemma8_8Defs
import all DerivedModel.Section8.Lemma8_8Local
import all DerivedModel.Section8.Lemma8_8Stages
import all DerivedModel.Section8.Lemma8_8Systems
import all DerivedModel.Section8.Measures
import all DerivedModel.Section8.MeasuresOrder
import all DerivedModel.Section8.MeasuresSuslin
import all DerivedModel.Section8.PartitionFlip
import all DerivedModel.Section8.PartitionIndexed
import all DerivedModel.Section8.Remark8_4
import all DerivedModel.Section8.Remark8_4Definable
import all DerivedModel.Section8.Remark8_4Inner
import all DerivedModel.Section8.Remark8_4Level
import all DerivedModel.Section8.Remark8_4Regular
import all DerivedModel.Section8.Remark8_4SBound
import all DerivedModel.Section8.Remark8_4SClass
import all DerivedModel.Section8.Remark8_4SCompl
import all DerivedModel.Section8.Remark8_4SDefs
import all DerivedModel.Section8.Remark8_4SDegrees
import all DerivedModel.Section8.Remark8_4SDegreesGame
import all DerivedModel.Section8.Remark8_4SDerived
import all DerivedModel.Section8.Remark8_4SEntries
import all DerivedModel.Section8.Remark8_4SExtension
import all DerivedModel.Section8.Remark8_4SFormula
import all DerivedModel.Section8.Remark8_4SLarge
import all DerivedModel.Section8.Remark8_4SLevelStar
import all DerivedModel.Section8.Remark8_4SLevels
import all DerivedModel.Section8.Remark8_4SLimit
import all DerivedModel.Section8.Remark8_4SLimitCollapse
import all DerivedModel.Section8.Remark8_4SLimitImage
import all DerivedModel.Section8.Remark8_4SLimitSymmetric
import all DerivedModel.Section8.Remark8_4SLimitTower
import all DerivedModel.Section8.Remark8_4SMinimal
import all DerivedModel.Section8.Remark8_4SModel
import all DerivedModel.Section8.Remark8_4SPreserve
import all DerivedModel.Section8.Remark8_4SPrikry
import all DerivedModel.Section8.Remark8_4SReduction
import all DerivedModel.Section8.Remark8_4SSeal
import all DerivedModel.Section8.Remark8_4SSealModel
import all DerivedModel.Section8.Remark8_4SSealed
import all DerivedModel.Section8.Remark8_4SSealing
import all DerivedModel.Section8.Remark8_4SSmall
import all DerivedModel.Section8.Remark8_4STail
import all DerivedModel.Section8.Remark8_4STransfer
import all DerivedModel.Section8.Remark8_4STrees
import all DerivedModel.Section8.Remark8_4STreesBound
import all DerivedModel.Section8.Remark8_4SUltrapower
import all DerivedModel.Section8.Remark8_4Singular
import all DerivedModel.Section8.Theorem8_1
import all DerivedModel.Section8.Theorem8_1Hull
import all DerivedModel.Section8.Theorem8_1Level
import all DerivedModel.Section8.Theorem8_1Reflection
import all DerivedModel.Section8.Theorem8_1Setting
import all DerivedModel.Section8.Theorem8_1Stage
import all DerivedModel.Section8.Theorem8_1Types
import all DerivedModel.Section8.Theorem8_5Codes
import all DerivedModel.Section8.Theorem8_5Compatibility
import all DerivedModel.Section8.Theorem8_5Game
import all DerivedModel.Section8.Theorem8_5Norms
import all DerivedModel.Section8.Theorem8_5Towers
import all DerivedModel.Section8.Theorem8_5Tree
import all DerivedModel.Section8.Theorem8_5Ultrafilter
import all DerivedModel.Section8.Theorem8_5Witness
import all DerivedModel.Section9.Defs
import all DerivedModel.Section9.Lemma9_4
import all DerivedModel.Section9.Theorem9_1
import all DerivedModel.Section9.Theorem9_1Conditions
import all DerivedModel.Section9.Theorem9_1Game
import all DerivedModel.Section9.Theorem9_1Measure
import all DerivedModel.Section9.Theorem9_1Rank
import all DerivedModel.Section9.Theorem9_2Game
import all DerivedModel.Section9.Theorem9_2Ultrapower
import all DerivedModel.Section9.Theorem9_3
import all DerivedModel.Section9.Theorem9_3Collapse
import all DerivedModel.Section9.Theorem9_3Definable
import all DerivedModel.Section9.Theorem9_3Extender
import all DerivedModel.Section9.Theorem9_3Stages
import all DerivedModel.Section9.Theorem9_3Trees
import all DerivedModel.Section9.Theorem9_3Uniform
import all DerivedModel.Sharp.Absolute
import all DerivedModel.Sharp.Class
import all DerivedModel.Sharp.Countable
import all DerivedModel.Sharp.Defs
import all DerivedModel.Sharp.Env
import all DerivedModel.Sharp.Existence
import all DerivedModel.Sharp.ExistenceClub
import all DerivedModel.Sharp.ExistenceLevels
import all DerivedModel.Sharp.ExistenceNormal
import all DerivedModel.Sharp.ExistenceRemarkable
import all DerivedModel.Sharp.ExistenceSmall
import all DerivedModel.Sharp.Formula
import all DerivedModel.Sharp.Gam
import all DerivedModel.Sharp.HC
import all DerivedModel.Sharp.Local
import all DerivedModel.Sharp.Remarkable
import all DerivedModel.Sharp.Statements
import all DerivedModel.Sharp.Stretch
import all DerivedModel.Sharp.Types
import all DerivedModel.Sharp.Unique
import all DerivedModel.Sharp.Wadge
import all DerivedModel.Sharp.WadgeClosed
import all DerivedModel.Sharp.WadgeClosedCollapse
import all DerivedModel.Sharp.WadgeClosedEmbedding
import all DerivedModel.Sharp.WadgeClosedLos
import all DerivedModel.Sharp.WadgeClosedUltrafilter
import all DerivedModel.Sharp.Witness
import all DerivedModel.Solution
import all SetModel.Determinacy.AdmissibleNorm
import all SetModel.Determinacy.AxiomOfDeterminacy
import all SetModel.Determinacy.BranchContradiction
import all SetModel.Determinacy.BranchStages
import all SetModel.Determinacy.CodedModels
import all SetModel.Determinacy.CodingComplexity
import all SetModel.Determinacy.CodingLemma
import all SetModel.Determinacy.CodingStep
import all SetModel.Determinacy.CofinalEmbeddings
import all SetModel.Determinacy.ConeMeasure
import all SetModel.Determinacy.Cones
import all SetModel.Determinacy.Construction
import all SetModel.Determinacy.ContinuouslyIllfounded
import all SetModel.Determinacy.CopyMaps
import all SetModel.Determinacy.DefinableWitness
import all SetModel.Determinacy.DependentChoice
import all SetModel.Determinacy.Elastic
import all SetModel.Determinacy.ElementaryHulls
import all SetModel.Determinacy.ExistsPartitionCardinals
import all SetModel.Determinacy.ExtenderUltrapower
import all SetModel.Determinacy.Extenders
import all SetModel.Determinacy.FlipSets
import all SetModel.Determinacy.Games
import all SetModel.Determinacy.Heights
import all SetModel.Determinacy.HomogeneousUB
import all SetModel.Determinacy.HullsInV
import all SetModel.Determinacy.ImagesOfReals
import all SetModel.Determinacy.InductiveSets
import all SetModel.Determinacy.Interleaving
import all SetModel.Determinacy.Iterations
import all SetModel.Determinacy.KunenMeasures
import all SetModel.Determinacy.Ladders
import all SetModel.Determinacy.LevelUltrapowers
import all SetModel.Determinacy.LevelWitness
import all SetModel.Determinacy.Lipschitz
import all SetModel.Determinacy.MartinSteel
import all SetModel.Determinacy.MartinSteelInV
import all SetModel.Determinacy.MeasureChoice
import all SetModel.Determinacy.MeasureCoding
import all SetModel.Determinacy.ModelEmbeddings
import all SetModel.Determinacy.Models
import all SetModel.Determinacy.NormedTrees
import all SetModel.Determinacy.NotExists
import all SetModel.Determinacy.PartitionCardinals
import all SetModel.Determinacy.PartitionMeasures
import all SetModel.Determinacy.RealCodes
import all SetModel.Determinacy.RealFormulas
import all SetModel.Determinacy.RealizedCopies
import all SetModel.Determinacy.RepresentedOrdinals
import all SetModel.Determinacy.Rounds
import all SetModel.Determinacy.ScaleUniformization
import all SetModel.Determinacy.SeedMeasures
import all SetModel.Determinacy.SequenceRecursion
import all SetModel.Determinacy.Stretching
import all SetModel.Determinacy.SystemOperations
import all SetModel.Determinacy.Systems
import all SetModel.Determinacy.TallLevels
import all SetModel.Determinacy.Theta
import all SetModel.Determinacy.Types
import all SetModel.Determinacy.UltrapowerLos
import all SetModel.Determinacy.UltrapowerModel
import all SetModel.Determinacy.Wadge
import all SetModel.Determinacy.WadgeDeterminacy
import all SetModel.Determinacy.WadgeOrder
import all SetModel.Determinacy.WeakHomogeneity
import all SetModel.Embeddings.ClassEmbeddings
import all SetModel.Embeddings.Cofinality
import all SetModel.Embeddings.CompleteUltrapower
import all SetModel.Embeddings.ElementaryMaps
import all SetModel.Embeddings.InnerModels
import all SetModel.Embeddings.Jonsson
import all SetModel.Embeddings.KunenInconsistency
import all SetModel.Embeddings.PredicateSatisfaction
import all SetModel.Embeddings.Relativization
import all SetModel.Embeddings.SetEmbeddings
import all SetModel.Embeddings.SingularCardinals
import all SetModel.Embeddings.Splitting
import all SetModel.Embeddings.StationarySets
import all SetModel.Embeddings.StronglyCompact
import all SetModel.Embeddings.Transfer
import all SetModel.Forcing.Absorption
import all SetModel.Forcing.BethFixed
import all SetModel.Forcing.BoxExtension
import all SetModel.Forcing.Closed
import all SetModel.Forcing.Descent
import all SetModel.Forcing.Distributive
import all SetModel.Forcing.Evaluate
import all SetModel.Forcing.Extension
import all SetModel.Forcing.ExtensionAxioms
import all SetModel.Forcing.ExtensionZFC
import all SetModel.Forcing.Filter
import all SetModel.Forcing.GenericExtension
import all SetModel.Forcing.Iteration
import all SetModel.Forcing.LevyCollapse
import all SetModel.Forcing.NameRank
import all SetModel.Forcing.Names
import all SetModel.Forcing.Ordinals
import all SetModel.Forcing.Prikry
import all SetModel.Forcing.Quotient
import all SetModel.Forcing.Relation
import all SetModel.Forcing.SetExtension
import all SetModel.Forcing.SmallExtensions
import all SetModel.Forcing.SmallForcing
import all SetModel.Forcing.SymmetricChain
import all SetModel.Forcing.SymmetricCollapse
import all SetModel.Forcing.Transfer
import all SetModel.Forcing.UniformRelation
import all SetModel.HODWoodin.BoundedWoodin
import all SetModel.HODWoodin.ConeDeterminacy
import all SetModel.HODWoodin.ConeDichotomy
import all SetModel.HODWoodin.ConeExtender
import all SetModel.HODWoodin.ConeInaccessible
import all SetModel.HODWoodin.ConeWoodin
import all SetModel.HODWoodin.DegreeModels
import all SetModel.HODWoodin.DegreePrikry
import all SetModel.HODWoodin.GenericPreservation
import all SetModel.HODWoodin.LargeSets
import all SetModel.HODWoodin.LevelFacts
import all SetModel.HODWoodin.ReflectionCodes
import all SetModel.HODWoodin.ReflectionFunction
import all SetModel.HODWoodin.StrongNormality
import all SetModel.HODWoodin.StrongNormalityCore
import all SetModel.HODWoodin.SymmetricReals
import all SetModel.HODWoodin.Vopenka
import all SetModel.HODWoodin.WoodinModel
import all SetModel.OrdinalDefinability.BasisDefs
import all SetModel.OrdinalDefinability.BasisUB
import all SetModel.OrdinalDefinability.Defs
import all SetModel.OrdinalDefinability.HOD
import all SetModel.OrdinalDefinability.HODL
import all SetModel.OrdinalDefinability.Hulls
import all SetModel.OrdinalDefinability.InL
import all SetModel.OrdinalDefinability.MeasuresAboveTheta
import all SetModel.OrdinalDefinability.NoMeasure
import all SetModel.Reflection.CompareTrees
import all SetModel.Reflection.ConeBranches
import all SetModel.Reflection.ConeUltrapower
import all SetModel.Reflection.GenericBranches
import all SetModel.Reflection.HullLevel
import all SetModel.Reflection.HullStatement
import all SetModel.Reflection.LevelReduction
import all SetModel.Reflection.Main
import all SetModel.Reflection.PointedCodes
import all SetModel.Reflection.PointedReal
import all SetModel.Reflection.PrikryTrees
import all SetModel.Reflection.SectionTrees
import all SetModel.Reflection.Setting
import all SetModel.Reflection.StationaryMissedSets
import all SetModel.Reflection.SymmetricExtension
import all SetModel.Reflection.SymmetricLevel
import all SetModel.Reflection.UltrapowerTreeAbsoluteness
import all SetModel.Reflection.WoodinModelTrees
import all SetModel.SetTheory.Axioms
import all SetModel.SetTheory.BethFixed
import all SetModel.SetTheory.Bijections
import all SetModel.SetTheory.BrouwerKleene
import all SetModel.SetTheory.Cardinals
import all SetModel.SetTheory.Choice
import all SetModel.SetTheory.ClassReflection
import all SetModel.SetTheory.ClassStructure
import all SetModel.SetTheory.Closure
import all SetModel.SetTheory.Club
import all SetModel.SetTheory.Collapse
import all SetModel.SetTheory.Constructible
import all SetModel.SetTheory.ConstructibleChoice
import all SetModel.SetTheory.ConstructibleCodes
import all SetModel.SetTheory.ConstructibleModel
import all SetModel.SetTheory.Definability
import all SetModel.SetTheory.DefnAttr
import all SetModel.SetTheory.Delta0
import all SetModel.SetTheory.Delta0Embeddings
import all SetModel.SetTheory.DerivedMeasures
import all SetModel.SetTheory.Elementary
import all SetModel.SetTheory.EndEmbedding
import all SetModel.SetTheory.EndEmbeddingFactor
import all SetModel.SetTheory.FinSeqOrder
import all SetModel.SetTheory.Hessenberg
import all SetModel.SetTheory.InnerMeasures
import all SetModel.SetTheory.LargeCardinals
import all SetModel.SetTheory.LeastLevel
import all SetModel.SetTheory.Levy
import all SetModel.SetTheory.LevyAbsoluteness
import all SetModel.SetTheory.LevyLevels
import all SetModel.SetTheory.Lift
import all SetModel.SetTheory.Magidor
import all SetModel.SetTheory.Measures
import all SetModel.SetTheory.ModelsOfZFC
import all SetModel.SetTheory.ModerateMeasures
import all SetModel.SetTheory.Mostowski
import all SetModel.SetTheory.Naturals
import all SetModel.SetTheory.OrderType
import all SetModel.SetTheory.Ordinals
import all SetModel.SetTheory.RankAlgebra
import all SetModel.SetTheory.Recursion
import all SetModel.SetTheory.ReflectingExtension
import all SetModel.SetTheory.Reflection
import all SetModel.SetTheory.Satisfaction
import all SetModel.SetTheory.SetModels
import all SetModel.SetTheory.Sets
import all SetModel.SetTheory.Skolem
import all SetModel.SetTheory.SmallSets
import all SetModel.SetTheory.Stationary
import all SetModel.SetTheory.Submodel
import all SetModel.SetTheory.Supercompact
import all SetModel.SetTheory.Uniform
import all SetModel.SetTheory.UniformAttr
import all SetModel.SetTheory.UniformRecursion
import all SetModel.SetTheory.UniformTerms
import all SetModel.SetTheory.WoodinEmbeddings
import all SetModel.SetTheory.WoodinLimit
import all SetModel.StationaryTower.CaptureChain
import all SetModel.StationaryTower.Defs
import all SetModel.StationaryTower.EndExtension
import all SetModel.StationaryTower.ExistsCollapse
import all SetModel.StationaryTower.GenericUltrapower
import all SetModel.StationaryTower.HullOrdinals
import all SetModel.StationaryTower.HullPair
import all SetModel.StationaryTower.ImageOfTrees
import all SetModel.StationaryTower.InternalCollapse
import all SetModel.StationaryTower.MeasureTransfer
import all SetModel.StationaryTower.Normality
import all SetModel.StationaryTower.OmegaClosed
import all SetModel.StationaryTower.Ordinals
import all SetModel.StationaryTower.SmallTowers
import all SetModel.StationaryTower.SymmetricExtension
import all SetModel.StationaryTower.Transfer
import all SetModel.StationaryTower.WellFounded
import all SetModel.StationaryTower.WoodinCapturing
import all SetModel.Suslin.BoundingLemma
import all SetModel.Suslin.Captured
import all SetModel.Suslin.ClassRelations
import all SetModel.Suslin.CodeClasses
import all SetModel.Suslin.CodeParts
import all SetModel.Suslin.CodedRelations
import all SetModel.Suslin.CodesOfTypes
import all SetModel.Suslin.ConeGame
import all SetModel.Suslin.CriticalCodes
import all SetModel.Suslin.EvaluatedCodes
import all SetModel.Suslin.GoodClasses
import all SetModel.Suslin.GoodTree
import all SetModel.Suslin.GoodTreeDefs
import all SetModel.Suslin.InfinitaryCodes
import all SetModel.Suslin.LargerModel
import all SetModel.Suslin.LargestSuslin
import all SetModel.Suslin.LocalConditions
import all SetModel.Suslin.NoDivergence
import all SetModel.Suslin.NotCoSuslin
import all SetModel.Suslin.OrdinalDeterminacy
import all SetModel.Suslin.PointedFunctions
import all SetModel.Suslin.PointedTrees
import all SetModel.Suslin.SecondPeriodicity
import all SetModel.Suslin.SmallTrees
import all SetModel.Suslin.StrongCodes
import all SetModel.Suslin.SuslinCoreDefs
import all SetModel.Suslin.SuslinDescent
import all SetModel.Suslin.SuslinOfCodes
import all SetModel.Suslin.SuslinStructure
import all SetModel.Suslin.SuslinTopDefs
import all SetModel.Suslin.SuslinTrees
import all SetModel.Suslin.SuslinTypes
import all SetModel.Suslin.TraceList
import all SetModel.Suslin.TraceRelations
import all SetModel.Suslin.TreeScale
import all SetModel.Suslin.TreeSections
import all SetModel.Suslin.TreeTypes
import all SetModel.Suslin.TypeClassBound
import all SetModel.Suslin.TypeCodeLength
import all SetModel.Suslin.TypeSemiscale
import all SetModel.Suslin.WellorderedUnions
import all SetModel.Ultrapower.Los
import all SetModel.UniversallyBaire.Absoluteness
import all SetModel.UniversallyBaire.Agreement
import all SetModel.UniversallyBaire.BelowLimit
import all SetModel.UniversallyBaire.BranchMeasures
import all SetModel.UniversallyBaire.ClosedForcing
import all SetModel.UniversallyBaire.Closure
import all SetModel.UniversallyBaire.CollapseReduction
import all SetModel.UniversallyBaire.CountableSystem
import all SetModel.UniversallyBaire.Defs
import all SetModel.UniversallyBaire.ExistsTrees
import all SetModel.UniversallyBaire.Flip
import all SetModel.UniversallyBaire.FlipOfChoice
import all SetModel.UniversallyBaire.GenericPoints
import all SetModel.UniversallyBaire.HomogeneousRanks
import all SetModel.UniversallyBaire.HomogeneousTrees
import all SetModel.UniversallyBaire.InitialTrees
import all SetModel.UniversallyBaire.MartinSolovay
import all SetModel.UniversallyBaire.MeasureSystem
import all SetModel.UniversallyBaire.MissedNames
import all SetModel.UniversallyBaire.MissedSets
import all SetModel.UniversallyBaire.OfTrees
import all SetModel.UniversallyBaire.Pi2
import all SetModel.UniversallyBaire.Preservation
import all SetModel.UniversallyBaire.RealQuantifiers
import all SetModel.UniversallyBaire.Semiscales
import all SetModel.UniversallyBaire.SmallExtensionMeasures
import all SetModel.UniversallyBaire.SuslinSets
import all SetModel.UniversallyBaire.SystemTrees
import all SetModel.UniversallyBaire.Threads
import all SetModel.UniversallyBaire.TreeAbsoluteness
import all SetModel.UniversallyBaire.Trees

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks, or that `packageLabels` gives. `route_check.py` (in the skill's `scripts/`)
compares these routes with the results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the library and of the package `SetModel`: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in the package `SetModel`, and, in a conditional formalization, the propositions assumed as
hypotheses. The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Martin, homogeneous sets are determined", ``DerivedModel.theorem2_7),
   ("Martin and Steel, projective determinacy", ``DerivedModel.theorem3_1),
   ("Martin and Steel, projective determinacy, projections", ``DerivedModel.theorem3_1_proj),
   ("Woodin, models of AD+ as derived models", ``DerivedModel.theorem7_2),
   ("Woodin, scales and bases for Sigma^2_1", ``DerivedModel.theorem8_1),
   ("Woodin, Sigma_1 reflection", ``DerivedModel.remark8_4),
   ("Martin, homogeneous trees under AD", ``DerivedModel.theorem8_5),
   ("Martin and Woodin, AD_R from Suslin sets", ``DerivedModel.theorem9_1),
   ("Woodin, Suslin sets from AD_R", ``DerivedModel.theorem9_2)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("dimension", ``DerivedModel.existsUnique_isDim),
   ("pi unique", ``DerivedModel.PiMap.unique),
   ("pi commute", ``DerivedModel.PiMap.comp),
   ("pi embedding", ``DerivedModel.exists_piEmb),
   ("ult zero", ``DerivedModel.exists_equiv_ult_zero),
   ("complete iff wf", ``DerivedModel.IsMeasTower.not_isDescT),
   ("complete iff wf (2)", ``DerivedModel.IsMeasTower.exists_isDescT),
   ("complete iff wf (3)", ``DerivedModel.ctblComplete_iff_towerWF),
   ("wadge", ``DerivedModel.IsHomK.preimage),
   ("intersections", ``DerivedModel.IsHomK.iInter),
   ("no complement", ``DerivedModel.exists_not_closed_compl),
   ("no measurables", ``DerivedModel.IsHomK.eq_funcs_of_no_measurable),
   ("Proposition 2.5", ``DerivedModel.proposition2_5),
   ("2.5 countable", ``DerivedModel.proposition2_5_countable),
   ("Remark 2.6", ``DerivedModel.remark2_6),
   ("Remark 2.6-absolute", ``DerivedModel.remark2_6_homogeneous),
   ("Theorem 2.7", ``DerivedModel.theorem2_7),
   ("Footnote 2", ``DerivedModel.footnote2),
   ("Footnote 2-increasing", ``DerivedModel.footnote2_increasing),
   ("Proposition 2.10", ``DerivedModel.IsWHomog.exists_homogeneous),
   ("Proposition 2.10 (2)", ``DerivedModel.IsHomog.isWHomK_proj),
   ("Proposition 2.10 (3)", ``DerivedModel.proposition2_10),
   ("closed projection", ``DerivedModel.isWHomK_projM),
   ("Proposition 2.12", ``DerivedModel.proposition2_12),
   ("homogeneous iff tree", ``DerivedModel.isHomK_iff_exists_tree),
   ("weakly homogeneous iff tree", ``DerivedModel.isWHomK_iff_exists_tree),
   ("via implies tree", ``DerivedModel.IsWHVia.isWHTree),
   ("Proposition 2.13", ``DerivedModel.isWHTree_omega_iff),
   ("tree projection", ``DerivedModel.IsWHTree.isWHomK),
   ("provably delta12", ``DerivedModel.provablyDelta12_isUBk),
   ("regularity", ``DerivedModel.regularity_of_isUBk),
   ("disjointness", ``DerivedModel.projM_disjoint_ext),
   ("disjointness (2)", ``DerivedModel.MS.exists_mem_projM_iff),
   ("disjointness (3)", ``DerivedModel.MS.exists_mem_proj_iff),
   ("ms projection", ``DerivedModel.projM_msTree),
   ("ground functions", ``DerivedModel.exists_ground_fn),
   ("ground functions (2)", ``DerivedModel.MS.exists_agree_of_interCl),
   ("homogeneity star", ``DerivedModel.IsHomog.star),
   ("ms star", ``DerivedModel.msTree_star),
   ("Footnote 3", ``DerivedModel.footnote3),
   ("homogeneous complement", ``DerivedModel.IsHomogFor.absCompl),
   ("Lemma 2.19", ``DerivedModel.lemma2_19),
   ("Theorem 2.20", ``DerivedModel.theorem2_20),
   ("tree complement", ``DerivedModel.IsWHTree.isAbsCompl),
   ("via star", ``DerivedModel.IsWHVia.star),
   ("Corollary 2.21", ``DerivedModel.corollary2_21),
   ("homogeneous weakly", ``DerivedModel.IsHomK.isWHomK),
   ("Theorem 3.1", ``DerivedModel.theorem3_1_proj),
   ("Theorem 3.1 (2)", ``DerivedModel.theorem3_1),
   ("Remark 3.2", ``DerivedModel.remark3_2),
   ("Remark 3.2-continuous", ``DerivedModel.remark3_2_continuous),
   ("Corollary 3.3", ``DerivedModel.corollary3_3),
   ("Corollary 3.4", ``DerivedModel.corollary3_4),
   ("Corollary 3.4 (2)", ``DerivedModel.HomLt.pre),
   ("Corollary 3.4 (3)", ``DerivedModel.HomLt.sdiff),
   ("Corollary 3.4 (4)", ``DerivedModel.HomLt.exRl),
   ("pd", ``DerivedModel.pd_of_isLimWoodin),
   ("pd extensions", ``DerivedModel.pd_ext),
   ("woodin limits", ``DerivedModel.IsLimWoodin.chkEmb),
   ("singletons", ``DerivedModel.HomLt.singleton),
   ("sequences", ``DerivedModel.exists_code_HomLt),
   ("sequences (2)", ``DerivedModel.HomLt.exists_code),
   ("sequences (3)", ``DerivedModel.exists_isExtn_sct),
   ("Lemma 3.5", ``DerivedModel.lemma3_5),
   ("Lemma 3.5 (2)", ``DerivedModel.projM_eq_ext),
   ("3.6 trees", ``DerivedModel.theorem3_6_trees),
   ("3.6 trees (2)", ``DerivedModel.hasTrees_real),
   ("Theorem 3.6", ``DerivedModel.theorem3_6),
   ("Theorem 3.6 (2)", ``DerivedModel.IsExtn.hcSat_iff),
   ("3.6 parameters", ``DerivedModel.theorem3_6_params),
   ("Theorem 3.7", ``DerivedModel.theorem3_7),
   ("Theorem 4.1", ``DerivedModel.theorem4_1),
   ("Remark 4.2", ``DerivedModel.remark4_2),
   ("Remark 4.3", ``DerivedModel.remark4_3),
   ("hom eq ub", ``DerivedModel.homLt_eq_uBk),
   ("Theorem 4.4", ``DerivedModel.theorem4_4),
   ("Theorem 4.5", ``DerivedModel.theorem4_5),
   ("Theorem 4.5 (2)", ``DerivedModel.StrongAt.exists_compl),
   ("Corollary 4.6", ``DerivedModel.corollary4_6),
   ("Corollary 4.6 (2)", ``DerivedModel.StrongAt.exists_exTree_compl),
   ("Corollary 4.7a", ``DerivedModel.corollary4_7a),
   ("Corollary 4.7b", ``DerivedModel.corollary4_7b),
   ("Corollary 4.7c", ``DerivedModel.corollary4_7c),
   ("Corollary 4.7c-wf", ``DerivedModel.corollary4_7c_wf),
   ("Corollary 4.8", ``DerivedModel.corollary4_8),
   ("Lemma 5.1", ``DerivedModel.lemma5_1),
   ("Theorem 5.2", ``DerivedModel.theorem5_2),
   ("5.2 baire", ``DerivedModel.isUBk_of_genericAbs_of_towerCorrect),
   ("leftmost scale", ``DerivedModel.isScale_leftmost),
   ("Theorem 5.3", ``DerivedModel.theorem5_3),
   ("star measure", ``DerivedModel.isMeasOn_ustar),
   ("Proposition 5.4", ``DerivedModel.proposition5_4),
   ("Proposition 5.4 (2)", ``DerivedModel.IsMeasOn.exists_ustar_eq),
   ("normal ultrafilters", ``DerivedModel.normal_ultrafilters),
   ("Lemma 5.5-1", ``DerivedModel.lemma5_5_1),
   ("Lemma 5.5-1 (2)", ``DerivedModel.mem_j_iff_subset),
   ("Lemma 5.5-claim", ``DerivedModel.lemma5_5_claim),
   ("Lemma 5.5-claim (2)", ``DerivedModel.exists_eq_app_j),
   ("Lemma 5.5-2", ``DerivedModel.lemma5_5_2),
   ("Lemma 5.5-2 (2)", ``DerivedModel.j_uord),
   ("Lemma 5.5-2-ground", ``DerivedModel.lemma5_5_2_ground),
   ("Lemma 5.5-3", ``DerivedModel.lemma5_5_3),
   ("Lemma 5.5-3 (2)", ``DerivedModel.SmallColl.piMap_iff),
   ("Lemma 5.5-3-diagram", ``DerivedModel.lemma5_5_3_diagram),
   ("Corollary 5.6-1", ``DerivedModel.corollary5_6_1),
   ("Corollary 5.6-1 (2)", ``DerivedModel.SysMatch.msTree_eq),
   ("Corollary 5.6-1 (3)", ``DerivedModel.SysMatch.homS_eq),
   ("Corollary 5.6-weak", ``DerivedModel.corollary5_6_1_weak),
   ("Corollary 5.6-2", ``DerivedModel.corollary5_6_2),
   ("Theorem 6.1", ``DerivedModel.theorem6_1),
   ("Theorem 6.1 (2)", ``DerivedModel.exists_UR_iff_ext),
   ("Remark 6.2", ``DerivedModel.remark6_2),
   ("Remark 6.2-homogeneous", ``DerivedModel.remark6_2_homogeneous),
   ("Remark 6.3", ``DerivedModel.remark6_3),
   ("Remark 6.4", ``DerivedModel.not_isUBk_realLt),
   ("Remark 6.4 (2)", ``DerivedModel.remark6_4),
   ("Remark 6.4-necessary", ``DerivedModel.remark6_4_necessary),
   ("no ad wellorder", ``DerivedModel.exists_wellorder_of_realsSigHom),
   ("no ad", ``DerivedModel.not_ad_of_realsSigHom),
   ("Remark 6.6-sharp", ``DerivedModel.remark6_6_sharp),
   ("Remark 6.6-implication", ``DerivedModel.remark6_6_implication),
   ("Remark 6.6-fails", ``DerivedModel.remark6_6_fails),
   ("Remark 6.6", ``DerivedModel.remark6_6),
   ("Remark 6.6-reduction", ``DerivedModel.remark6_6_reduction),
   ("Remark 6.6-truth", ``DerivedModel.remark6_6_truth),
   ("hom star sets", ``DerivedModel.mem_Homstar_iff_exists_isStar),
   ("theory independent", ``DerivedModel.derivedM_theory_independent),
   ("homstar compl", ``DerivedModel.compl_mem_Homstar),
   ("adplus suslin", ``DerivedModel.adPlus_of_suslin),
   ("Footnote 7", ``DerivedModel.footnote7),
   ("Footnote 10", ``SetModel.AD.exists_local_code),
   ("Footnote 11-ordinal-determinacy", ``SetModel.AD.not_ctrOD),
   ("Footnote 11", ``SetModel.AD.not_ctrBo),
   ("Lemma 7.3", ``DerivedModel.hcSat_star_iff),
   ("Lemma 7.3 (2)", ``DerivedModel.lemma7_3),
   ("Theorem 7.1", ``DerivedModel.theorem7_1),
   ("Theorem 7.2", ``DerivedModel.theorem7_2),
   ("7.2 extension", ``DerivedModel.theorem7_2_extension),
   ("7.2 extension (2)", ``DerivedModel.theorem7_2_extension_singular),
   ("7.2 lambda", ``DerivedModel.theorem7_2_lambda),
   ("Lemma 7.5", ``DerivedModel.lemma7_5),
   ("Lemma 7.5 (2)", ``DerivedModel.exists_hcStar),
   ("Lemma 7.7", ``DerivedModel.sublemma7_7),
   ("Lemma 7.6", ``DerivedModel.lemma7_6),
   ("Lemma 7.6 (2)", ``DerivedModel.TowerStage.π_incl₂),
   ("7.4 adplus", ``DerivedModel.adPlus_LCD),
   ("Lemma 7.4", ``DerivedModel.lemma7_4),
   ("sharp", ``DerivedModel.IsSharp.exists_class),
   ("Footnote 15", ``DerivedModel.exists_isSharp_of_not_inL),
   ("Corollary 7.8", ``DerivedModel.corollary7_8),
   ("Theorem 8.1", ``DerivedModel.theorem8_1),
   ("Lemma 8.2", ``DerivedModel.lemma8_2),
   ("Lemma 8.2-relative", ``DerivedModel.lemma8_2_relative),
   ("Lemma 8.2-coded", ``DerivedModel.lemma8_2_coded),
   ("8.2 counterexample coOD", ``DerivedModel.not_scaleProperty_coOD),
   ("8.2 counterexample coOD derived", ``DerivedModel.derivedM_not_scaleProperty_coOD),
   ("8.2 counterexample", ``DerivedModel.not_scaleProperty_countable),
   ("8.2 counterexample derived", ``DerivedModel.derivedM_not_scaleProperty_countable),
   ("8.2 real parameters", ``DerivedModel.not_scaleProperty_real_parameters),
   ("Footnote 24", ``DerivedModel.exists_isDelta21_of_pair),
   ("derived scale", ``DerivedModel.derivedM_scaleProperty),
   ("Lemma 8.3-bounded", ``DerivedModel.scaleProperty_of_bounded_trees),
   ("Lemma 8.3", ``DerivedModel.lemma8_3),
   ("Lemma 8.3-regular", ``DerivedModel.lemma8_3_of_regular),
   ("Lemma 8.3-adplus", ``DerivedModel.lemma8_3_adPlus),
   ("od sigma21", ``DerivedModel.sigma21Coll_odIn),
   ("Remark 8.4", ``DerivedModel.remark8_4),
   ("Remark 8.4-od", ``DerivedModel.remark8_4_od),
   ("Theorem 8.5", ``DerivedModel.theorem8_5),
   ("Theorem 8.6", ``DerivedModel.theorem8_6),
   ("Theorem 8.6 (2)", ``DerivedModel.AD.isWellOn_ultR),
   ("Footnote 19", ``DerivedModel.footnote19),
   ("Lemma 8.7-bounded", ``DerivedModel.lemma8_7_bounded),
   ("Lemma 8.7", ``DerivedModel.lemma8_7),
   ("Lemma 8.8", ``DerivedModel.lemma8_8),
   ("Lemma 8.8 (2)", ``DerivedModel.StgF.real),
   ("hsys closed", ``DerivedModel.isClosed_HSys),
   ("Theorem 9.1", ``DerivedModel.theorem9_1),
   ("Theorem 9.2", ``DerivedModel.theorem9_2),
   ("adr suslin", ``DerivedModel.adr_iff_suslin),
   ("Lemma 9.4", ``DerivedModel.lemma9_4),
   ("no od scale", ``DerivedModel.exists_no_od_scale),
   ("adr iff", ``DerivedModel.adr_derivedM_iff),
   ("homstar initial", ``DerivedModel.derivedM_eq_inL),
   ("homstar initial (2)", ``DerivedModel.inL_of_not_scs),
   ("Corollary 9.5", ``DerivedModel.corollary9_5),
   ("Theorem 9.3", ``DerivedModel.theorem9_3),
   ("consistency adr", ``DerivedModel.exists_model_adr)]

/-- The TeX labels of the numbered results that the package `SetModel` proves. Its docstrings do not
name the paper. -/
meta def packageLabels : List (Name × String) :=
  []

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/DerivedModel/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``DerivedModelChallenge.exists_genExt,
   ``DerivedModelChallenge.genExt_unique,
   ``DerivedModelChallenge.exists_star,
   ``DerivedModelChallenge.theorem7_1,
   ``DerivedModelChallenge.theorem9_3,
   ``DerivedModelChallenge.theorem5_3]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `SetModel`, the package of set theory,
or under the root `DerivedModel` (`External/`, the paper's library and the Solution), but not the
Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`SetModel).isPrefixOf m || (`DerivedModel).isPrefixOf m && m != `DerivedModel.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no comma, and no space unless they begin
like a label of a lemma or a corollary: the candidates for its TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    let spaces : Bool := part.toList.any (·.isWhitespace) && !("lemma:".isPrefixOf part || "cor:".isPrefixOf part)
    if inside && !part.isEmpty && !part.toList.contains ',' && !spaces then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← match packageLabels.lookup n with
      | some l => pure #[l]
      | none => docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
