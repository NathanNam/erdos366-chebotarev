import BandCheck
import U68Grouped
import V68Original
import V68Reduce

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

variable {Y : Type} {q : D → Y} {s : ℝ}
    {Q : ℝ → Read Z.series (fun _ => Env.atom I D)}

/-- Each starting group admits every sufficiently large common height.
The precision choices are local to the chosen lift. The series and
context in which the readings are compared are unchanged. -/
theorem prepare (h : Original Z I D Y q Q s) :
    ∀ᶠ T : ℝ in atTop, ∃ Q', Request Z I D T Y q Q' s ∧ Q 0 = Q' 0 := by
  cases h with
  | @tap Y _ _ q s hs =>
    filter_upwards [eventually_ge_atTop s] with t ht
    exact ⟨_,Request.tap q hs ht,rfl⟩
  | @jet E _ _ _ ι σ J n L m j b hκ hJ hn hl hm hj hb hi q w hw β S o F ho hoj hf hs he =>
    have hp : 1 < (p:ℝ) := by exact_mod_cast v.resPrime.prop.one_lt
    let G := branchOf (v := v) ι σ
    have hQ : 1 < (p:ℝ)^(Tile.place G).f :=
      one_lt_pow₀ hp (Tile.place G).f_pos.ne'
    obtain ⟨c,hbc,_,hc,hi',hu⟩ := Erdos366.Product.complete_band hQ hb hi
    have hbound : ∀ᶠ T : ℝ in atTop, ∀ r ∈ S, ∀ᵐ z ∂logHaar, z ∈ c → F r z ≤ T := by
      apply (eventually_all_finite S.finite_toSet).mpr
      intro r hr
      obtain ⟨A,hA⟩ := (hf r hr).bdd
      filter_upwards [eventually_ge_atTop A] with T hT
      exact logHaar_ae_pos.mono fun z hz _ => (hA z hz).trans hT
    filter_upwards [hbound,eventually_ge_atTop 0] with T hT ht
    obtain ⟨U,hU⟩ := hc.upper
    obtain ⟨N,l,M,hN,_,hLl,hl',hm',hX,hkeep⟩ :=
      choose_precision v.resPrime (max J j) n L (U*T)
    have hj' : j ≤ max J j := le_max_right _ _
    have hJ' : 1 ≤ max J j := hJ.trans (le_max_left ..)
    have hE : ∀ᵐ z ∂logHaar, z ∈ c → z*T ≤ top v.resPrime N l M :=
      Eventually.of_forall fun z hz => (mul_le_mul_of_nonneg_right (hU hz) ht).trans hX
    obtain ⟨W,hW,hr⟩ := raise_lift Z ι σ hw hLl (show j ≤ l by omega)
    have hS : ∀ r ∈ S, ∀ᵐ z ∂logHaar, z ∉ c → F r z = 0 :=
      fun r hr => (hs r hr).mono fun _ hz hz' => hz (fun e => hz' (hbc e))
    refine ⟨_,Request.jet ι σ hκ hJ' hN hl' hm' hj' hc hi' hu hE q W hW S o F ho hf hS hT,?_⟩
    exact Finset.sup_congr rfl fun r e => preserve Z I ι σ hκ hJ hn (hoj r e)
      hl hLl hm hm' hb (hf r e) (hs r e) (he r e) (hkeep n le_rfl L m) hr

end
end Erdos366.Product
