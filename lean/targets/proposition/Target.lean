import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

open scoped BigOperators

def annealingDegree {N : ℕ} (A : Fin N → Fin N → Prop) [DecidableRel A]
    (j : Fin N) : ℕ :=
  (Finset.univ.filter (fun i => A i j)).card

noncomputable def annealingGibbs {N : ℕ} (E : Fin N → ℝ) (b : ℝ) : Fin N → ℝ :=
  fun i => Real.exp (-b * E i) / ∑ j, Real.exp (-b * E j)

noncomputable def annealingEdgeWeight {N : ℕ} (A : Fin N → Fin N → Prop)
    [DecidableRel A] (E : Fin N → ℝ) (b : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if A i j then
      annealingGibbs E b i /
        ((annealingDegree A j : ℝ) * (annealingGibbs E b i + annealingGibbs E b j))
    else 0

noncomputable def annealingGlauber {N : ℕ} (A : Fin N → Fin N → Prop)
    [DecidableRel A] (E : Fin N → ℝ) (b : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1 - ∑ l, annealingEdgeWeight A E b l j
    else annealingEdgeWeight A E b i j

def annealingRun {N : ℕ} (A : Fin N → Fin N → Prop) [DecidableRel A]
    (E : Fin N → ℝ) (β : ℕ → ℝ) (p : ℕ → Fin N → ℝ) : Prop :=
  (∀ t, (∀ i, 0 ≤ p t i) ∧ ∑ i, p t i = 1) ∧
  p 0 = annealingGibbs E (β 0) ∧
  (∀ t, p (t + 1) = (annealingGlauber A E (β (t + 1))).mulVec (p t))

noncomputable def annealingMeanEnergy {N : ℕ} (E p : Fin N → ℝ) : ℝ :=
  ∑ i, E i * p i

noncomputable def annealingEnergyRate {N : ℕ} (E : Fin N → ℝ) (β : ℕ → ℝ)
    (p : ℕ → Fin N → ℝ) (k : ℕ) : ℝ :=
  (annealingMeanEnergy E (p (k + 1)) - annealingMeanEnergy E (p k)) /
    (annealingMeanEnergy E (annealingGibbs E (β (k + 1))) - annealingMeanEnergy E (p k))

/-- Under real splitting and at least two states, the second root in descending order,
counted with its algebraic multiplicity. -/
noncomputable def annealingSecondEigenvalue {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (P.charpoly.roots.sort (fun x y : ℝ => y ≤ x)).getD 1 0

def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (A : Fin N → Fin N → Prop) [DecidableRel A]
    (E : Fin N → ℝ) (β : ℕ → ℝ) (p : ℕ → Fin N → ℝ) (k : ℕ) (m : ℝ),
    2 ≤ N →
    (∀ i j, A i j → A j i) →
    (∀ i, ¬ A i i) →
    (∀ j, 1 ≤ annealingDegree A j) →
    (∀ i j, A i j → annealingDegree A i = annealingDegree A j) →
    (∀ t, 0 < β t) →
    StrictMono β →
    annealingRun A E β p →
    annealingMeanEnergy E (p (k + 1)) ≤ annealingMeanEnergy E (p k) →
    annealingMeanEnergy E (annealingGibbs E (β k)) ≤ annealingMeanEnergy E (p k) →
    annealingMeanEnergy E (annealingGibbs E (β (k + 1))) ≤
      annealingMeanEnergy E (annealingGibbs E (β k)) →
    annealingMeanEnergy E (annealingGibbs E (β (k + 1))) ≠ annealingMeanEnergy E (p k) →
    let P := annealingGlauber A E (β (k + 1))
    P.charpoly.Splits →
    0 < m →
    m ≤ 1 →
    0 < 1 - annealingSecondEigenvalue P →
    1 / (1 - annealingSecondEigenvalue P) ≤ 1 / m →
    m ≤ annealingEnergyRate E β p k
