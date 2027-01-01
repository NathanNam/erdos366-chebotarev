import AO76Mid

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {L : PriceModel} {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [AddCommGroup V]
  {A : Env X} {I J K : Sector} {b : Body L X} {x : X → V} {d : ℝ}

/-- At every finite height, the raw increase from adjoining both witnesses
and the dominating residual is exactly the independent price of a fresh tap
on the whole sector. This holds in every separated old context. -/
theorem floor_splice (h : I.Bisect J K) (hd : 0 ≤ d) (hb : b.Sep)
    (ht : A.Typed I x) (hx : Holds b (tap L 0 x)) :
    (attach b x d).cost (arena A J K V) - b.cost A =
      price I d (Real.log (Fintype.card V)) := by
  apply le_antisymm
  · exact sub_le_iff_le_add'.mpr (attach_upper h hd hb ht hx)
  have hm := midpoint A hb x d J K
  have hh := high h hd (hb.shift (up d)) (raised hx _) A
  have hu := twice h hd hb ht hx
  dsimp only at hm hu
  linarith only [hm,hh,hu]

/-- Identification with both the actual seed at port zero and the fresh
one-variable tap. Neither is defined by the increment. -/
theorem subtraction (h : I.Bisect J K) (hd : 0 ≤ d) (hb : b.Sep)
    (ht : A.Typed I x) (hx : Holds b (tap L 0 x)) :
    (attach b x d).cost (arena A J K V) - b.cost A -
      (seed L V d).cost (world J K V) = 0 ∧
    (seed L V d).cost (world J K V) =
      (tap L (up d) id).cost (Env.atom I V) := by
  have hf := cost_atom L V I (Finset.singleton_nonempty (up d))
  rw [taps_singleton,Sector.w_singleton,Nat.card_eq_fintype_card] at hf
  rw [floor_splice h hd hb ht hx,seed_exact L V h hd,hf]
  exact ⟨sub_self _,rfl⟩

end
end Erdos366.Splice
