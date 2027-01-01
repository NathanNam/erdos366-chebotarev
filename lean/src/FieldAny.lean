import FieldBare

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] {a b M : ℕ} {R : Idx → ℂ}
  {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ} {V : Idx → Family F}
  {x y : F} {A : ℤ} {p : Nat.Primes} {δ : ℝ}

theorem swap_nonreal {z w u : ℂ} (hz : z^2+z+1=0) (hw : w^2+w+1=0)
    (hn : notReal z u) : notReal w u := by
  have h : (w-z)*(w+z+1)=0 := by linear_combination hw-hz
  rcases mul_eq_zero.mp h with h|h
  · rwa [sub_eq_zero.mp h]
  have he : w-w^2*u = -((1-u)+(z-z^2*u)) := by
    linear_combination (1+u)*h - u*hz - u*hw
  unfold notReal at hn ⊢
  rw [he,map_neg,map_add]
  intro hc
  apply hn
  linear_combination -hc

/-- For a ≥ 36, splitting the cover and adjoining a primitive cube root suffice.
The complex enumeration is arbitrary. -/
theorem realizes_any (ha : 36 ≤ a) (hz : Z^2+Z+1=0)
    (he : ∀ z : ℂ, Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-e (U i))) :
    Realizes a b e Z U := by
  obtain ⟨T,ht⟩ := root_list ha b
  have hζ := zeta_eq hexRoot_coords.1 hexRoot_coords.2
  have hw : (e Z)^2+e Z+1=0 := by simpa using congrArg e hz
  refine ⟨hz,he,?_,?_⟩
  · obtain ⟨π,hπ⟩ := root_permutation (fun i => e (U i)) T
      ((eval_factorization _ _ he).symm.trans (eval_factorization _ _ ht.poly))
    intro i
    exact swap_nonreal hζ hw (by rw [hπ i]; exact ht.nonreal _)
  · have hs := list_sum_eq he ht.poly (fun t => Real.log (archSq (e Z) t))
    simp only [sameHex hw hζ] at hs ⊢
    rw [hs,ht.average]

theorem realizes_exists (ha : 36 ≤ a) (b : ℕ) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Realizes a b f z u := by
  obtain ⟨R,hr⟩ := root_list ha b
  obtain ⟨E,ff,nf,gf,f,z,u,hl⟩ := common_lifts hr Nat.prime_two
  exact ⟨E,ff,nf,f,z,u,realizes_of_lifts hr hl⟩
#check realizes_any

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms swap_nonreal
#print axioms realizes_any
#print axioms realizes_exists
