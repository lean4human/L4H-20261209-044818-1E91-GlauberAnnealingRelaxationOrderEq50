-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.StatisticalMechanics.GlauberRelaxationOrderRefutation

open D5.S3.StatisticalMechanics

private theorem annealingGlauber_eq {N n : ℕ} (A : Fin N → Fin N → Prop)
    [DecidableRel A] (E : Fin N → ℝ) (b : ℝ)
    (hdegree : ∀ j, annealingDegree A j = n) :
    annealingGlauber A E b = GlauberRelaxationOrderRefutation.glauber n A E b := by
  have edgeWeight_eq :
      annealingEdgeWeight A E b = GlauberRelaxationOrderRefutation.edgeWeight n A E b := by
    ext i j
    change (if A i j then annealingGibbs E b i /
        ((annealingDegree A j : ℝ) * (annealingGibbs E b i + annealingGibbs E b j))
      else 0) = _
    rw [hdegree j]
    rfl
  unfold annealingGlauber GlauberRelaxationOrderRefutation.glauber
  rw [edgeWeight_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  apply GlauberRelaxationOrderRefutation.result
  intro N n A _ E β p k m hN hregular hβpos hβmono hrun hsplit hm hm1 hdec habove hcool hden hgap
  obtain ⟨hn, hsymm, hirrefl, hdegree⟩ := hregular
  change ∀ j, annealingDegree A j = n at hdegree
  have hP (b : ℝ) :
      annealingGlauber A E b = GlauberRelaxationOrderRefutation.glauber n A E b :=
    annealingGlauber_eq A E b hdegree
  obtain ⟨hprob, hinitial, hstep⟩ := hrun
  have hrun' : annealingRun A E β p :=
    ⟨hprob, hinitial, fun t => by simpa only [hP] using hstep t⟩
  have hsplit' : (annealingGlauber A E (β (k + 1))).charpoly.Splits := by
    simpa only [hP] using hsplit
  have hgap' : m ≤ 1 - annealingSecondEigenvalue (annealingGlauber A E (β (k + 1))) := by
    rw [hP]
    exact hgap
  have hgapPos := lt_of_lt_of_le hm hgap'
  have htime :
      1 / (1 - annealingSecondEigenvalue (annealingGlauber A E (β (k + 1)))) ≤ 1 / m := by
    apply (div_le_div_iff₀ hgapPos hm).2
    simpa only [one_mul] using hgap'
  have hdegreePos (j : Fin N) : 1 ≤ annealingDegree A j := by
    simpa only [hdegree] using hn
  have hedges (i j : Fin N) (_ : A i j) : annealingDegree A i = annealingDegree A j :=
    (hdegree i).trans (hdegree j).symm
  exact htarget N A E β p k m hN hsymm hirrefl hdegreePos hedges hβpos hβmono hrun'
    hdec habove hcool hden hsplit' hm hm1 hgapPos htime
