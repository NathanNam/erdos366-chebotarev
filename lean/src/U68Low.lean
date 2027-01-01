import U68Entry

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

theorem tiny (hb : IsBand b) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → ∀ᵐ z ∂logHaar, z ∈ b → z * rise 0 t b z ≤ d := by
  obtain ⟨M,hM⟩ := hb.upper
  have hm : ∀ᶠ t : ℝ in 𝓝 0, M*t < d :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using hd : M*(0:ℝ) < d))
  filter_upwards [hm] with t ht h
  refine Eventually.of_forall fun z hz => ?_
  rw [rise_of_mem _ _ hz,max_eq_right h]
  exact (mul_le_mul_of_nonneg_right (hM hz : z ≤ M) h).trans ht.le

variable {Y : Type} {T : ℝ} {q : D → Y} {R : Family Z I D}

/-- Simultaneously valid for every nonnegative sufficiently small height.
No independence or coordinatewise restriction on a lift is used here. -/
theorem starts (h : Entry Z I D T Y q R) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → R 0 t = Read.tap (up t) (fun _ => q) := by
  cases h with
  | tap q => exact Eventually.of_forall fun t _ => by simp only [add_zero]
  | @jet E _ _ _ ι σ J n L m j b hκ hJ hn hl hm hj hb hi hu he q w hw =>
    let G := branchOf (v := v) ι σ
    have hd : 0 < Real.log p / (Tile.place G).e :=
      div_pos (Real.log_pos (by exact_mod_cast v.resPrime.prop.one_lt))
        (by exact_mod_cast (Tile.place G).e_pos)
    filter_upwards [tiny hb hd] with t ht h0
    obtain ⟨hf,hs,hc⟩ := rect_data h0 hb
    refine Read.ext fun W x hx => ?_
    have htx : W.Has (Probe.tap (up 0) : Probe Z.series I _) (fun i ω => w i (x i ω)) := by
      rw [up_zero,World.has_tap]
      exact ⟨(World.assigns_atom.mp hx).1.map w,(World.assigns_atom.mp hx).2.map w⟩
    rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),World.sees_tap,
      and_iff_right hx,and_iff_right hx,
      on_lift Z I ι σ h0 hκ hJ hn hl hm hj hb hi hu hf hs
        (by simpa only [sub_zero] using hc) (ht h0) W _ htx
        (fun i ω => q (x i ω)) (fun i ω => hw i (x i ω)),World.has_tap]
    exact and_iff_right ((World.assigns_atom.mp hx).1.map (fun _ => q))

end
end Erdos366.Product
