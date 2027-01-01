import VolParallel
import VolIdeal
import VolNorm
import VolLocal

/-! A sufficient limiting construction. Choose a single approximating plan
for all determinant and operator tests. The existence of these data at
the required points and the comparison theorem are still assumptions. -/
namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K} {n : ℕ}

def IdealBounds (x y : K) (C B T A H : ℝ) (m j M k n : ℕ) (η : ℝ) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (D : Inputs x y P S L n) (F : ℕ → D.Plans) (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ),
    (∀ l, (F l).c = D.flag.c) ∧ (∀ l, (F l).d = D.flag.d) ∧
    (∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j))) ∧
    D.Ideal X ∧
    (∀ τ, Inputs.idealHS2 X τ < (H * (n:ℝ)^m)^2) ∧
    (∑ t, R (counts D.marked t)) ≤ A * Module.finrank ℚ K * (n:ℝ)^2 ∧
    dispersion D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (T/n + η/4) * cubic K n ∧
    residue D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (B*j*k*(1+1/(n:ℝ))*(1/(n:ℝ)+1/(k:ℝ))^2 + η) * cubic K n ∧
    archError D.build.data (target K n) ≤
      (C*((j:ℝ)/M*(1+1/(n:ℝ))+(1/(n:ℝ)+1/(2*(j:ℝ)))^2) + η) * cubic K n


theorem add_defect {a b t η v : ℝ}
    (ha : a ≤ (t+η/4)*v) (hb : |b| < η/4*v) : a+b ≤ (t+η/2)*v := by
  linarith only [ha,(le_abs_self _).trans hb.le]

theorem fixed_energy (D : Inputs x y P S L n) (J : D.Plans) (e d t : ℝ) :
    dispersion (D.replaceFlag J).build.data e d = dispersion D.build.data e d ∧
    residue (D.replaceFlag J).build.data e d = residue D.build.data e d ∧
    archError (D.replaceFlag J).build.data t = archError D.build.data t := by
  have hl (j : P) (l : L) : leaf (D.replaceFlag J).build.data j l = leaf D.build.data j l := by
    funext g u
    change (@ite ℕ (D.marked j l g u) (Classical.propDecidable _) 1 0) =
      (@ite ℕ (D.marked j l g u) (Classical.propDecidable _) 1 0)
    rfl
  have hp (j : P) : packet (D.replaceFlag J).build.data j = packet D.build.data j := by
    funext g u
    simp only [packet,hl]
  simp only [dispersion,residue,archError,leafCost,energy,hp,hl]
  simp only [Presentation.data,Inputs.build,Inputs.replaceFlag,eq_self,and_self]

theorem input_of_ideal {C B T A H η : ℝ} {m j M k : ℕ}
    (hn : 0 < n) (he : Even n) (hη : 0 < η)
    (h : IdealBounds x y C B T A H m j M k n η) :
    InputBounds x y C B T A H m j M k n η := by
  obtain ⟨P,S,L,p,s,l,D,F,X,hc,hd,hX,hb,h₀,hr,h₁,h₂,h₃⟩ := h
  have hpos : 0 < cubic K n := by
    have hf : 0 < Module.finrank ℚ K := Module.finrank_pos
    unfold cubic
    positivity
  have hε : 0 < η/4 * cubic K n := mul_pos (by positivity) hpos
  have hf := Inputs.factor_of_ideal (D:=D) (F:=F) (X:=X) hc hd hX hb
  have hsmall := Inputs.eventually_small he hf hε
  have hnorm := Inputs.eventually_HS (D:=D) (F:=F) (X:=X) hX h₀
  obtain ⟨r,hs,hnorm'⟩ := (hsmall.and hnorm).exists
  obtain ⟨hdisp,hres,harch⟩ :=
    fixed_energy D (F r) (Module.finrank ℚ K) (fieldDisc K) (target K n)
  refine ⟨P,S,L,p,s,l,D.replaceFlag (F r),hnorm',hr,?_,hres.le.trans h₂,harch.le.trans h₃⟩
  exact add_defect (hdisp.le.trans h₁) hs

def IdealEstimates (A : ℤ) : Prop :=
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
    ∃ A₀ H : ℝ, ∃ m : ℕ, 0 ≤ A₀ ∧ 1 ≤ H ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n →
      IdealBounds (1-u) (Z-Z^2*u) C B T A₀ H m j M k n η

theorem inputs_of_ideal {A : ℤ} (h : IdealEstimates A) : InputEstimates A := by
  intro R hR ζ hz hn i
  obtain ⟨C,hc,hj⟩ := h R hR ζ hz hn i
  refine ⟨C,hc,fun j hj' => ?_⟩
  obtain ⟨b,hb⟩ := hj j hj'
  refine ⟨b,?_⟩
  intro M hm hp F ff nf gf e Z u hf hZ hu
  obtain ⟨B,hB,hk⟩ := hb M hm hp F e Z u hf hZ hu
  refine ⟨B,hB,fun k hk' => ?_⟩
  obtain ⟨T,hT,hη⟩ := hk k hk'
  refine ⟨T,hT,fun η he => ?_⟩
  obtain ⟨A₀,H,m,ha,hh,n₀,hrow⟩ := hη η he

  refine ⟨A₀,H,m,ha,hh,n₀,?_⟩
  intro n hn' hp' hev
  exact input_of_ideal hp' hev he (hrow n hn' hp' hev)

theorem from_ideal (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → IdealEstimates (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_inputs hc (fun a lo hi => inputs_of_ideal (hp a lo hi)) scan

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.input_of_ideal
#print axioms Global366.SlotEnergy.Component.inputs_of_ideal
#check Global366.SlotEnergy.Component.from_ideal
#print axioms Global366.SlotEnergy.Component.from_ideal
