import W68Coordinate

namespace Erdos366.First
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

variable (Z) (hm : L ≤ m+1) (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)

def listenAt (i : Z.ι) (x : Over E (T Z L i)) : Out Z L i :=
  ∑ d, φ i (modO (v.resPrime.val^L) (Over.basis E d)) * W.late hm (Over.proj d x)

theorem listen_good (i : Z.ι) {ψ : ModO E (v.resPrime.val^L) →+* Out Z L i}
    (h : φ i = ψ.toAddMonoidHom) (x : Over E (T Z L i)) :
    listenAt Z hm φ i x = Over.lift (W.late hm) (ψ.comp (modO (v.resPrime.val^L))) x := by
  conv_rhs => rw [← Over.sum x,map_sum]
  unfold listenAt
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul,Over.lift_l,Over.lift_r,h,mul_comm]
  rfl

theorem tensor_supply (hκ : 0 < κ) (hf : Window 0 f) {Ω : World Z.series}
    {x : Ω.Val (fun i => Over E (T Z L i))}
    (hx : Ω.Has (unshifted Z E L m I f) x) :
    Ω.Has (lowerWin Z I L f) (fun i ω => listenAt Z hm φ i (x i ω)) := by
  rw [unshifted,World.has_pull,World.has_pi] at hx
  refine (World.has_sum (d := Finset.univ) (fun d _ =>
    scalar_mul hκ hf (fun i => φ i (modO _ (Over.basis E d)))
      (coordinate hκ hf hm (hx.2 d)))).congr ?_
  exact Eventually.of_forall fun i => funext fun ω => by
    rw [Finset.sum_apply,Finset.sum_apply]
    rfl

end
end Erdos366.First
