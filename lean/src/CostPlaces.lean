import OrthoFinal

/-! At fixed data a plan changes neither the prime-by-prime left side
of the length comparison nor any of the three costs determined by
profiles. No integral structure on the algebraic exchange basis is
required here. The comparison and the existence of inputs remain separate. -/
namespace Global366.SlotEnergy.Component.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K} {n : ℕ}
  (D : Inputs x y P S L n) (F : D.Plans) (Y : System K (Module.finrank ℚ K) n)

/- At an active leading block all entries agree for the same readout.
Neither old packet entries nor the earlier-block coefficients need agree. -/
omit [IsGalois ℚ K] in
theorem same_leading (hc : F.c = D.flag.c) (hd : F.d = D.flag.d)
    (g : Aut K) (u : ℝ) (hu : 0 < u) (i j : Coord n S)
    (hi : 0 < finalOrders D.scalar n g u i) (he : block j = block i) :
    (D.replaceFlag F).build.rows.finalRows g u i j =
      D.build.rows.finalRows g u i j := by
  change F.rows.finalRows g u i j = D.flag.rows.finalRows g u i j
  rw [F.on_block g u hu i j hi he,D.flag.on_block g u hu i j hi he,hc,hd]

theorem same_lengthPrime (p : Nat.Primes) :
    (D.replaceFlag F).build.lengthPrime Y p = D.build.lengthPrime Y p := by
  rfl

theorem same_packetCosts :
    (D.replaceFlag F).build.packetCosts = D.build.packetCosts := by
  rfl

theorem same_fixed_costs (e d t : ℝ) :
    (∀ p, (D.replaceFlag F).build.lengthPrime Y p = D.build.lengthPrime Y p) ∧
    (D.replaceFlag F).build.packetCosts = D.build.packetCosts ∧
    dispersion (D.replaceFlag F).build.data e d = dispersion D.build.data e d ∧
    residue (D.replaceFlag F).build.data e d = residue D.build.data e d ∧
    archError (D.replaceFlag F).build.data t = archError D.build.data t :=
  ⟨D.same_lengthPrime F Y, D.same_packetCosts F, fixed_energy D F e d t⟩

/-- Moving to another plan for fixed weights changes only the logdet
in the numerical inequality. Admissibility of the weights is separate. -/
theorem lengthStatement_rewrite (T : Family K) (t : (K →ₐ[ℚ] ℂ) → P → ℝ) :
    (D.replaceFlag F).build.lengthStatement Y T t ↔
      let e : ℝ := Module.finrank ℚ K
      let Δ := (n:ℝ) * Fixed.intervalR
      let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
      (∑' p, D.build.lengthPrime Y p) ≤
        Δ * (Bsym - e * gram n) + (∑ k, R (D.scalar k) / e * B (D.scalar k)) +
        e * (∑' p, metricFlags T n p) + D.build.packetCosts +
        ((D.replaceFlag F).build.rows.logdet + frameFee (counts D.marked) t) := by
  rfl

theorem same_except_logdet (T : Family K) (t : (K →ₐ[ℚ] ℂ) → P → ℝ)
    (h : D.build.lengthStatement Y T t)
    (hle : D.build.rows.logdet ≤ (D.replaceFlag F).build.rows.logdet) :
    (D.replaceFlag F).build.lengthStatement Y T t := by
  unfold Presentation.lengthStatement at h ⊢
  exact h.trans (add_le_add le_rfl (add_le_add hle le_rfl))

end
end Global366.SlotEnergy.Component.Inputs
open Global366.SlotEnergy.Component.Inputs
#print axioms same_leading
#print axioms lengthStatement_rewrite
#print axioms same_lengthPrime
#print axioms same_packetCosts
#print axioms same_fixed_costs
#print axioms same_except_logdet
