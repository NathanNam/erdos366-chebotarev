import AbelPackets

namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Splice.Cross.Tail.Reflection.Progression
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def SmallPerMark (A : ℤ) (ε : ℝ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
    ∀ i : Idx, ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (e : F →ₐ[ℚ] ℂ) (Z u : F),
    Polynomial.IsSplittingField ℚ F (enlarged A M) →
    e Z = ζ → e u = R i →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n → AtCost (1-u) (Z-Z^2*u) n ε

theorem small_per_mark (A : ℤ) {ε : ℝ} (heps : 0 < ε) : SmallPerMark A ε := by
  have h := estimates_all A
  have hs : 0 < ε/42 := by positivity
  intro R hR ζ hz hn i
  obtain ⟨C,hc,stage1⟩ := h R hR ζ hz hn i
  obtain ⟨j,hj,hround⟩ := scale_cut hs (4*C)
  obtain ⟨m₀,stage2⟩ := stage1 j hj
  obtain ⟨m₁,_,hprime⟩ := scale_cut hs (2*C*j)
  refine ⟨max m₀ m₁, ?_⟩
  intro M hm hp F ff nf gf e Z u hf hZ hu
  obtain ⟨B,hb,stage3⟩ := stage2 M ((le_max_left _ _).trans hm) hp F e Z u hf hZ hu
  obtain ⟨k,hk,hstep⟩ := scale_cut hs (8*B*j)
  obtain ⟨T,_,stage4⟩ := stage3 k hk
  obtain ⟨n₀,stage5⟩ := stage4 (ε/42) hs
  obtain ⟨n₁,_,hdeg⟩ := scale_cut hs T
  refine ⟨n₀+n₁+j+k, ?_⟩
  intro n hlarge hpos he
  apply cost_of_rows (stage5 n (by omega) hpos he) heps.le
  have hJ : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hK : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hM : (0:ℝ) < (M:ℝ) := by exact_mod_cast hp.pos
  have hnj : (j:ℝ) ≤ n := by exact_mod_cast (show j≤n by omega)
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k≤n by omega)
  refine (shrink C B T j M k n (ε/42) hc hb hJ hK hM hnj hnk).trans ?_
  linarith only [hround j le_rfl, hprime M ((le_max_right _ _).trans hm),
    hstep k le_rfl,hdeg n (by omega)]

def SmallTogether (A : ℤ) (ε : ℝ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
        (e : F →ₐ[ℚ] ℂ) (Z : F) (U : Idx → F),
          e Z = ζ ∧ (∀ i, e (U i) = R i) ∧
          ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n → ∀ i, AtCost (1-U i) (Z-Z^2*U i) n ε

theorem small_together (A : ℤ) {ε : ℝ} (heps : 0 < ε) : SmallTogether A ε := by
  have h := small_per_mark A heps
  intro R hR ζ hz hn
  choose m hm using h R hR ζ hz hn
  obtain ⟨M,hM,hprime⟩ := Nat.exists_infinite_primes (univ.sup m)
  obtain ⟨F,k,f,g,e,Z,U,hF,hZ,hU⟩ := common_field A M hprime.pos R hR ζ hz
  have enough (i : Idx) := hm i M ((le_sup (f:=m) (mem_univ i)).trans hM)
    hprime F e Z (U i) hF hZ (hU i)
  choose t ht using enough
  exact ⟨F,k,f,g,e,Z,U,hZ,hU,univ.sup t,fun n hn hp he i =>
    ht i n ((le_sup (f:=t) (mem_univ i)).trans hn) hp he⟩

theorem degree_cover_eps (A : ℤ) {δ : ℝ} (hd : 0.023835 < δ) : DegreeCover A δ := by
  intro R hR ζ hz hn
  have heps : 0 < δ - 6 * 0.0039725 := by linarith
  obtain ⟨F,k,f,g,e,Z,U,hZ,hU,n₀,hs⟩ := small_together A heps R hR ζ hz hn
  let b := n₀ + 1
  have hp : 0 < b+b := by unfold b; omega
  have he : Even (b+b) := ⟨b,rfl⟩
  refine ⟨F,k,f,g,e,Z,U,hZ,hU,fun _ => δ,fun _ => by linarith,?_,?_⟩
  · simp [Idx]
  intro i
  obtain ⟨P,S,L,p,s,l,d,hr,hb⟩ := hs (b+b) (by unfold b; omega) hp he i
  refine ⟨b+b,hp,he,P,S,L,p,s,l,d,hr,?_⟩
  exact hb.trans (mul_le_mul_of_nonneg_right (degree_budget_gt δ _ hp).le
    (by unfold Orders.J; positivity))

#check estimates_all
#check assembly_all
#check small_together
#check degree_cover_eps

end
end Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component
#print axioms SmallPerMark
#print axioms small_per_mark
#print axioms SmallTogether
#print axioms small_together
#print axioms degree_cover_eps
