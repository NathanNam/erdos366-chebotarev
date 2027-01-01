import M68Transfer
import M68Tensor

namespace Erdos366.Gate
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

variable {I₁ I₂ O : Sector} {C : Cut} {s t : Set ℝ}
  {h : ℝ → ℝ} {a : ℝ} {j₁ j₂ : ℕ}

variable (Z) [IsGalois ℚ E] (G : Fontaine.Branch v.resPrime E)
local notation "A" => action Z E L m
local notation "slot" => monomial v.resPrime G

theorem on_pack (hκ : 0 < κ) (hf : Fits Z L (zoomed v.resPrime κ m f))
    (hg : Fits Z L (zoomed v.resPrime κ m g)) (hh : Fits Z L (zoomed v.resPrime κ m h))
    (hi : I₁ ≤ C.I) (hj : I₂ ≤ C.I)
    (he₁ : 0 < j₁ → EnergyLe I₁ I₂ C.J f (fun _ => 0) h)
    (he₂ : 0 < j₂ → EnergyLe I₁ I₂ C.J (fun _ => 0) g h)
    {Ω : World Z.series} {x y : Ω.Val (fun i => Over E (T Z L i))}
    (hx : Ω.Has ((A).ker (slot j₁) (pack E I₁ hf)).raw x)
    (hy : Ω.Has ((A).ker (slot j₂) (pack E I₂ hg)).raw y) :
    Ω.Supplies C ((A).ker (slot (j₁+j₂)) (pack E C.J hh)) (x*y) := by
  exact combine A (slotXi (prism v.resPrime) 0 G) j₁ j₂ hi hj
    (stable_multi Z E _ (stable_one Z C.J hh))
    (fun hk _ _ => tensor_tap Z E hκ hf hh hi hj (he₁ hk))
    (fun hk _ _ => tap_tensor Z E hκ hg hh hi hj (he₂ hk)) hx hy

theorem on_literal (hκ : 0 < κ) (hf : Fits Z L (zoomed v.resPrime κ m f))
    (hg : Fits Z L (zoomed v.resPrime κ m g)) (hh : Fits Z L (zoomed v.resPrime κ m h))
    (hi : I₁ ≤ C.I) (hj : I₂ ≤ C.I)
    (he₁ : 0 < j₁ → EnergyLe I₁ I₂ C.J f (fun _ => 0) h)
    (he₂ : 0 < j₂ → EnergyLe I₁ I₂ C.J (fun _ => 0) g h)
    {Ω : World Z.series} {x y : Ω.Val (fun _ => ModO E (p^L))}
    (hx : Ω.Has (Rho.read I₁ (slot j₁) hf).raw x)
    (hy : Ω.Has (Rho.read I₂ (slot j₂) hg).raw y) :
    Ω.Supplies C (Rho.read C.J (slot (j₁+j₂)) hh) (x*y) := by
  obtain ⟨ht,hx'⟩ := BProbe.has_pull.mp hx
  obtain ⟨hu,hy'⟩ := BProbe.has_pull.mp hy
  refine World.supplies_pull.mpr ⟨World.supplies_bot_mul hi hj ht hu,?_⟩
  refine (on_pack Z G hκ hf hg hh hi hj he₁ he₂ hx' hy').congr
    (Eventually.of_forall fun i => funext fun ω => ?_)
  exact (map_mul (Over.literal (t_cast Z L i)) (x i ω) (y i ω)).symm

end
end Erdos366.Gate
