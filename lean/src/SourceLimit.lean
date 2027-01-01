import ComponentSource

/-! Selection of the scales in the final estimate of section 9.
The row estimates themselves remain open. The common error currency
here is the field degree times the cube of the symmetric degree. -/
namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

def stage (C B T j M k n η : ℝ) :=
  T/n + B*j*k*(1+1/n)*(1/n+1/k)^2 +
    C*(j/M*(1+1/n)+(1/n+1/(2*j))^2) + 3*η

theorem shrink (C B T j M k n η : ℝ)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hj : 1 ≤ j) (hk : 0 < k) (hm : 0 < M)
    (hn : j ≤ n) (hnk : k ≤ n) :
    stage C B T j M k n η ≤ T/n + 8*B*j/k + (2*C*j/M + 4*C/j) + 3*η := by
  have jp : 0 < j := by linarith
  have np : 0 < n := by linarith
  have h1 : 1+1/n ≤ 2 := by
    have := (div_le_one np).mpr (hj.trans hn)
    linarith
  have h2 : 1/n+1/k ≤ 2/k := by
    have := one_div_le_one_div_of_le hk hnk
    rw [show (2:ℝ)/k = 1/k+1/k by ring]
    exact add_le_add this le_rfl
  have h3 : 1/n+1/(2*j) ≤ 2/j := by
    rw [show (2:ℝ)/j = 1/j+1/j by ring]
    exact add_le_add (one_div_le_one_div_of_le jp hn)
      (one_div_le_one_div_of_le jp (by linarith))
  have h4 : 4*C/j^2 ≤ 4*C/j := by
    exact div_le_div_of_nonneg_left (by positivity) jp (by nlinarith)
  unfold stage
  calc
    _ ≤ T/n + B*j*k*2*(2/k)^2 + C*(j/M*2+(2/j)^2) + 3*η := by gcongr
    _ = T/n + 8*B*j/k + (2*C*j/M+4*C/j^2) + 3*η := by field_simp; ring
    _ ≤ _ := by gcongr

theorem cutoff (c : ℝ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ m : ℕ, b ≤ m → c/(m:ℝ) ≤ 1/2000 := by
  obtain ⟨b,h⟩ := exists_nat_gt (2000*c)
  refine ⟨b+1,by omega, fun m hm => ?_⟩
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have hbm : (b:ℝ) ≤ m := by exact_mod_cast (show b ≤ m by omega)
  apply (div_le_iff₀ mp).mpr
  linarith

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
def cubic (E : Type) [Field E] [NumberField E] (n : ℕ) : ℝ :=
  Module.finrank ℚ E * (n:ℝ)^3

/-- One and the same finite presentation satisfies all three bounds.
C precedes all scales. B precedes the number of steps, and T precedes n. -/
def RowBounds (x y : E) (C B T : ℝ) (j M k n : ℕ) (η : ℝ) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (d : Presentation x y P S L n), d.Regular ∧
    dispersion d.data (Module.finrank ℚ E) (fieldDisc E) +
      metricError d.data (metricInfinity x y n (fun _ _ _ => 0)) ≤
      (T/n + η) * cubic E n ∧
    residue d.data (Module.finrank ℚ E) (fieldDisc E) ≤
      (B*j*k*(1+1/(n:ℝ))*(1/(n:ℝ)+1/(k:ℝ))^2 + η) * cubic E n ∧
    archError d.data (target E n) ≤
      (C*((j:ℝ)/M*(1+1/(n:ℝ))+(1/(n:ℝ)+1/(2*(j:ℝ)))^2) + η) * cubic E n

theorem small_of_rows {x y : E} {C B T : ℝ} {j M k n : ℕ} {η : ℝ}
    (h : RowBounds x y C B T j M k n η)
    (hb : stage C B T j M k n η ≤ 7/2000) : Small x y n := by
  obtain ⟨P,S,L,p,s,l,d,hr,h1,h2,h3⟩ := h
  refine ⟨P,S,L,p,s,l,d,hr,?_⟩
  have hc : 0 ≤ cubic E n := by unfold cubic; positivity
  have hJ : (7/2000:ℝ)*cubic E n ≤ 0.025*(Module.finrank ℚ E*Orders.J n) := by
    unfold cubic Orders.J
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ha := (mul_le_mul_of_nonneg_right hb hc).trans hJ
  unfold stage at ha
  unfold errors
  linarith only [ha,h1,h2,h3]

/-- The finite version of the three estimates at the end of section 9.
The common truncation and basis choices are hidden inside RowBounds,
and must work for arbitrarily small positive approximation error. -/
def Estimates (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
    ∀ i : Idx, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
    ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (e : F →ₐ[ℚ] ℂ) (Z u : F),
    Polynomial.IsSplittingField ℚ F (enlarged A M) →
    e Z = ζ → e u = R i →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ T : ℝ, 0 ≤ T ∧ ∀ η : ℝ, 0 < η →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n →
      RowBounds (1-u) (Z-Z^2*u) C B T j M k n η

theorem select_scales {A : ℤ} (h : Estimates A) : PerMark A := by
  intro R hR ζ hz hn i
  obtain ⟨C,hc,stage1⟩ := h R hR ζ hz hn i
  obtain ⟨j,hj,hround⟩ := cutoff (4*C)
  obtain ⟨m₀,stage2⟩ := stage1 j hj
  obtain ⟨m₁,_,hprime⟩ := cutoff (2*C*j)
  refine ⟨max m₀ m₁, ?_⟩
  intro M hm hp F ff nf gf e Z u hf hZ hu
  obtain ⟨B,hb,stage3⟩ := stage2 M ((le_max_left _ _).trans hm) hp F e Z u hf hZ hu
  obtain ⟨k,hk,hstep⟩ := cutoff (8*B*j)
  obtain ⟨T,_,stage4⟩ := stage3 k hk
  obtain ⟨n₀,stage5⟩ := stage4 (1/2000) (by norm_num)
  obtain ⟨n₁,_,hdeg⟩ := cutoff T
  refine ⟨n₀+n₁+j+k, ?_⟩
  intro n hlarge hpos he
  apply small_of_rows (stage5 n (by omega) hpos he)
  have hJ : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hK : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hM : (0:ℝ) < (M:ℝ) := by exact_mod_cast hp.pos
  have hnj : (j:ℝ) ≤ n := by exact_mod_cast (show j≤n by omega)
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k≤n by omega)
  refine (shrink C B T j M k n (1/2000) hc hb hJ hK hM hnj hnk).trans ?_
  linarith only [hround j le_rfl, hprime M ((le_max_right _ _).trans hm),
    hstep k le_rfl,hdeg n (by omega)]

theorem from_estimates (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → Estimates (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_source hc (fun a lo hi => select_scales (hp a lo hi)) scan

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.shrink
#print axioms Global366.SlotEnergy.Component.small_of_rows
#print axioms Global366.SlotEnergy.Component.select_scales
#print axioms Global366.SlotEnergy.Component.from_estimates
