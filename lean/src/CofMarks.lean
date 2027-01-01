import AbelRange

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}

def support (a b : ℕ) := (primes a b).subtype Nat.Prime

structure RootList (a b : ℕ) (R : Idx → ℂ) : Prop where
  poly : ∀ z, Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-R i)
  nonreal : ∀ i, notReal hexRoot (R i)
  average : (∑ i, Real.log (archSq hexRoot (R i)))/24 = Profile366.arch a b

def Lifts (A : ℤ) (M : ℕ) (R : Idx → ℂ) (e : F →ₐ[ℚ] ℂ) (Z : F) (U : Idx → F) : Prop :=
  Polynomial.IsSplittingField ℚ F (enlarged A M) ∧ e Z = hexRoot ∧ ∀ i, e (U i) = R i

theorem root_list (ha : 36 ≤ a) (b : ℕ) : ∃ R, RootList a b R := by
  have u := hexRoot_coords
  have hA : Profile366.signed a b = 64*((orient a b : ℤ):ℂ) := by
    unfold Profile366.signed orient
    split <;> simp
  obtain ⟨R,hR,hN,hH⟩ := complexFamily a b _ hA hexRoot
    (fun _ z _ hU => all_nonreal ha z hU u.1 u.2)
  refine ⟨R,fun z => ?_,hN,hH.trans (mark_height _ _ _ u.1 u.2)⟩
  rw [evalCover,hR]

theorem common_lifts (hR : RootList a b R) (hp : M.Prime) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a b) M R f z u :=
  common_field _ M hp.pos R hR.poly hexRoot (zeta_eq hexRoot_coords.1 hexRoot_coords.2)

theorem lifts_zeta {A : ℤ} (h : Lifts A M R e Z U) : Z^2+Z+1=0 := by
  apply e.injective
  change e (Z^2+Z+1) = e 0
  rw [map_add,map_add,map_pow,map_one,map_zero,h.2.1]
  exact zeta_eq hexRoot_coords.1 hexRoot_coords.2

theorem lifts_nonreal (hR : RootList a b R) (h : Lifts (orient a b) M R e Z U)
    (i : Idx) : notReal (e Z) (e (U i)) := by
  rw [h.2.1,h.2.2]
  exact hR.nonreal i

theorem large_costs (hR : RootList a b R) (he : 0 < ε) :
    ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a b) M R f z u →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → 0 < n → Even n → ∀ i, AtCost (1-u i) (z-z^2*u i) n ε := by
  choose m hm using small_per_mark _ he R hR.poly hexRoot
    (zeta_eq hexRoot_coords.1 hexRoot_coords.2) hR.nonreal
  refine ⟨univ.sup m,?_⟩
  intro M hM hp E ff nf gf f z u hl
  choose t ht using fun i => hm i M ((le_sup (f:=m) (mem_univ i)).trans hM)
    hp E f z (u i) hl.1 hl.2.1 (hl.2.2 i)
  exact ⟨univ.sup t,fun n hn hpos hev i =>
    ht i n ((le_sup (f:=t) (mem_univ i)).trans hn) hpos hev⟩

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms support
#print axioms RootList
#print axioms Lifts
#print axioms root_list
#print axioms common_lifts
#print axioms lifts_zeta
#print axioms lifts_nonreal
#print axioms large_costs
