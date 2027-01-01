import AO76Cost

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

open Erdos366.Carry Erdos366.CarryCut
variable {X ι : Type} {r : ℕ} {I J K : Sector} {P : Plane} {d H s : ℝ}
variable [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {L : PriceModel} {A : Env X} {b : Body L X} {x : X → ι → ℤ} {Y S : ℝ}

omit [Nonempty X] in
theorem cut_add (b c : Body L X) (x : X → ι → ℤ) (r : ℕ) (d : ℝ) (P : Plane) (H s : ℝ) :
    cut (b+c) x r d P H s = cut b x r d P H s + c.comap Prod.fst := by
  unfold cut attach base
  rw [comap_add]
  ac_rfl

/-- Any old list can be attached in either order. Both net costs are
in [0,E], so the difference in list costs has absolute value at most E. -/
theorem perturb (h : I.Bisect J K) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hs : 0 ≤ s) (hS : 1 ≤ S) (hm : Real.exp (Y+S) ≤ (modulus r : ℝ))
    (hw : Real.log (modulus r) * (K.w ({0} ∪ {P}) - K.w {0}) ≤ H*S*Real.exp (-S))
    (hb : b.Sep) (ht : A.Typed I x) (hx : Holds b (tap L 0 x))
    (hv : ∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y)
    (c : Body L X) :
    let B := cut b x r d P H s
    let Γ := arena A J K (Box ι r)
    |((B + c.comap Prod.fst).cost Γ - B.cost Γ) - ((b+c).cost A - b.cost A)| ≤
      errorBound (Fintype.card ι) s H S := by
  have h₁ := net_cost h hd hH hs hS hm hw hb ht hx hv
  have h₂ := net_cost h hd hH hs hS hm hw (hb.add_right c) ht (hx.right _) hv
  dsimp only at h₁ h₂ ⊢
  rw [cut_add] at h₂
  exact abs_le.mpr ⟨by linarith only [h₁.2,h₂.1],by linarith only [h₁.1,h₂.2]⟩

omit [Nonempty X] in
theorem cut_structure (hb : b.Sep) (ht : A.Typed I x) (hx : Holds b (tap L 0 x))
    (J K : Sector) (r : ℕ) (d : ℝ) (P : Plane) (H s : ℝ) :
    let B := cut b x r d P H s
    B.Sep ∧ (arena A J K (Box ι r)).Typed J keep ∧ Holds B (tap L 0 keep) ∧
      Holds B (tap L 0 (old x r)) ∧ (arena A J K (Box ι r)).Typed I (old x r) :=
  ⟨((attach_sep hb).add_right _).add_right _, (y_type A J K ι r).post liftBox,
    kept_floor b x r d P H s, ((old_floor hx r (s*d)).right _).right _, old_type x ht r⟩

end
end Erdos366.Splice
