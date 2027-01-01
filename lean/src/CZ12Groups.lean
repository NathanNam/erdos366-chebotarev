import CZ12Family

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.LeafScale
open Erdos366.UniformStep Erdos366.SourceCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Cone.Proof
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.ProbeCalculus
variable {β : Type} {G : ℕ} {V : ℝ}

/-- A full run of single pieces with a common principal split prime.
The source interval and placement data are supplied. No generators,
digit assignments or costs are given. -/
def Singles (G : ℕ) (V : ℝ) (ps : Gal(E/ℚ) → ℕ)
    (R : Gal(E/ℚ) → List (Entry β E)) : Prop :=
  ∃ (q : ℕ) (v : PPlace E q) (l : β) (g : Gal(E/ℚ)) (r : Gal(E/ℚ) → Entry β E),
    q.Prime ∧ Split E q ∧ (primeAt v g).IsPrincipal ∧ Real.log q + budget E ≤ V ∧
    (∀ a, ps a = q) ∧ (∀ a, R a = [r a]) ∧
    (∀ a, (r a).leaf = l) ∧ (∀ a, (r a).aut = g) ∧
    (∀ a, width (r a) ≤ Real.log q) ∧ (∀ a, Real.log q ≤ width (r a) + grain G)

/-- A completion needs no factor-by-factor principality. -/
def Closing (G : ℕ) (V : ℝ) (p : ℕ) (R : List (Entry β E)) : Prop :=
  p.Prime ∧ Split E p ∧ Nonempty (PPlace E p) ∧ Real.log p ≤ V ∧
  (∀ i, used R i = Finset.univ) ∧ ∀ i g, Completion (Real.log p) (pad G) R i g

theorem singles_factors [IsGalois ℚ E] {ps : Gal(E/ℚ) → ℕ}
    {R : Gal(E/ℚ) → List (Entry β E)} (h : Singles G V ps R) :
    ∃ m : Gal(E/ℚ) → β → Multiplier E,
      (∀ a, Slot G V (ps a) (R a) (m a)) ∧
      ∀ i, ∃ z : ℤ, ∏ a, ((m a i).value : E) = (z:E) := by
  obtain ⟨q,v,l,g,r,hq,sp,pr,hv,eq,rs,leaf,aut,low,high⟩ := h
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨m,_,z,_,slots,_,_,_,prod⟩ :=
    single_run (Equiv.refl _) v sp l g pr r leaf aut low high hv
  refine ⟨m,fun a => ?_,fun i => ⟨if i = l then z else 1,?_⟩⟩
  · rw [eq a,rs a]; exact slots a
  · rw [prod i]; split <;> simp

theorem closing_factor [IsGalois ℚ E] {R : List (Entry β E)} (h : Closing G V p R) :
    ∃ m : β → Multiplier E, Slot G V p R m ∧ ∀ i, ((m i).value : E) = (p:E) := by
  obtain ⟨hp,sp,⟨v⟩,hv,full,tiles⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨_,finish_slot v sp full tiles hv,fun i => ?_⟩
  change ((p:𝓞 E) : E) = _
  rw [RingOfIntegers.coe_eq_algebraMap,map_natCast]

end
end Erdos366.RunFactors
