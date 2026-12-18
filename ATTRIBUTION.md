# Third-party Lean code

The eight files named `Zhang0.lean` through `Zhang7.lean` adapt parts of [Binary prime sums modulo powers of the variable over finite fields](https://github.com/ryzfsu/binary-prime-sums-modulo-variable-powers/tree/945b8b2282a3a3c4276595d70515e1de755957af), copyright © 2026 Ruiyi Zhang. The Lean source is distributed under the [Apache License 2.0](LICENSE). The linked revision is `945b8b2282a3a3c4276595d70515e1de755957af`. See the author’s [proof map](https://ryzfsu.github.io/lean/binary-prime-sums-modulo-variable-powers/) and [paper](https://doi.org/10.5281/zenodo.24945999).

## Changes for A393032

The adaptation groups selected modules, replaces the umbrella Mathlib import with narrower imports, and updates API names and proof steps for Lean 4.33.1. It omits applications to prime pairs. `Zhang7.lean` uses the fibre counts to expose the inverse-root bound on its own. Style and unused-variable lints from changes in the Lean version are disabled in some adapted files. The kernel checks the proofs. Each section identifies the corresponding upstream module, with the original authorship notice retained.

The connection to the A393032 character sums is separate. It uses the logarithmic derivative modulo a power of X, the extra factor of the L-polynomial for an even character and the first coefficient of that polynomial. Those steps are in `Logarithm.lean`, `Character.lean`, `Even.lean`, `RootBound.lean`, `Bridge.lean` and `Endpoint.lean`.

## Source map

* **Zhang0.lean** uses `Core/Statements`, `ConsumerXPower`.
* **Zhang1.lean** uses `Core/FormalEuler`, `Core/ArithmeticEuler`, `RootsExist`, `FieldJacobi`, `TwoTrunc`, `XPowerFactor`.
* **Zhang2.lean** uses `Core/RootMoments`, `Core/HayesLogDerivative`, `Core/NormFiber`, `Orbit`, `LangMoment`, `Core/RootRadius`, `EvenEventualRadius`, `EvenTransfer`, `RootBoundsFromExtensionCounts`.
* **Zhang3.lean** uses `LangTower`, `LangTowerWeights`, `LangTowerWeightCount`, `LangBombieriWeights`, `LangTowerDegree`, `WeightedAdjoin`, `LangTowerMultiplicativeWeights`, `WeightedDetBound`, `LangTowerWeightedNorm`.
* **Zhang4.lean** uses `BombieriAuxiliary`, `BombieriCount`, `TowerAuxiliary`, `CoordinateNormCount`, `LangTowerBaseChange`, `SplitAdjoin`, `TowerFiber`, `TowerNormCount`, `LangTowerTwist`, `TowerFibreUpper`, `BombieriMoment`, `TowerFibreMoment`.
* **Zhang5.lean** uses `FixedSubfield`, `TwistDictionary`, `LangFrobenius`, `LangTruncated`, `SplitFrobenius`, `OrbitLabels`, `ResidueLabelCard`, `OrbitPartition`, `GeomLabelPartition`.
* **Zhang6.lean** uses `OrbitFrobeniusMap`, `GeometricFiberPoint`, `FiberFrobenius`, `PointWildRelation`, `PrincipalCoefficients`, `PrincipalTransfer`, `WildFiber`, `LabelDictAndPartition`.
* **Zhang7.lean** uses `DischargeOfFibreCounts`, `UnconditionalClosure`.

## Lean kernel replay

The driver [ReplayBatch958.lean](ReplayBatch958.lean) follows Lean 4.33.1's LeanChecker.lean, copyright (c) 2023 Kim Morrison. All rights reserved. Authors Kim Morrison and Sebastian Ullrich. Released under the Apache 2.0 license. Our version loads only the prerequisites of each batch and checks the ordered local modules, the presence of the resulting constants and the final statements. It records the number of declarations and theorems.
