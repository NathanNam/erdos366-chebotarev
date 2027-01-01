import AO76Body

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {L : PriceModel} {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [AddCommGroup V]
  {A : Env X} {I J K : Sector} {b : Body L X} {x : X → V} {d : ℝ}

theorem vertical (I : Sector) (hd : 0 ≤ d) : I.w {0,up d} - I.dot 0 = I.dot (up d) := by
  simpa using Carry.width I hd

theorem attach_upper (h : I.Bisect J K) (hd : 0 ≤ d) (hb : b.Sep)
    (ht : A.Typed I x) (hx : Holds b (tap L 0 x)) :
    (attach b x d).cost (arena A J K V) ≤ b.cost A + price I d (Real.log (Fintype.card V)) := by
  have hh := charge (base_sep hb) (diff_type h ht) (diff_held hx) (up d)
  rw [vertical I hd, base_cost hb] at hh
  exact hh

theorem seed_exact (L : PriceModel) (V : Type) [Fintype V] [AddCommGroup V]
    (h : I.Bisect J K) (hd : 0 ≤ d) :
    (seed L V d).cost (world J K V) = price I d (Real.log (Fintype.card V)) := by
  apply le_antisymm _ (seed_lower L V h hd)
  have hy : Holds (pair L V 0 0) (tap L 0 Prod.fst) := holds_tap.right _
  have hz : Holds (pair L V 0 0) (tap L 0 Prod.snd) := holds_tap.left _
  have hs : Holds (pair L V 0 0) (tap L 0 total) :=
    compute hy hz (fun _ _ a c => congrArg₂ (· + ·) a c)
  have hh := charge (pair_sep L V 0 0) (total_type h) hs (up d)
  rw [vertical I hd,pair_cost] at hh
  simpa [seed,price] using hh

/-- With the port already held at the high site, interchange the residual
with the sum of witnesses at that site. The two factors are independent. -/
theorem high (h : I.Bisect J K) (hd : 0 ≤ d) (hb : b.Sep)
    (hx : Holds b (tap L (up d) x)) (A : Env X) :
    (attach b x d).cost (arena A J K V) = b.cost A + price I d (Real.log (Fintype.card V)) := by
  have e := (port_held hx).swap_tap (g := diff x) (g' := total ∘ Prod.snd)
    (fun u v hv => by
      change x u.1 = x v.1 at hv
      simp [diff,hv])
  unfold attach
  rw [e]
  have he := cost_prod A (world J K V) hb (seed_sep L V d)
  rw [seed_exact L V h hd] at he
  unfold seed at he
  rw [comap_add,comap_tap,← add_assoc] at he
  exact he

end
end Erdos366.Splice
