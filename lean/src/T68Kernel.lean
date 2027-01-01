import T68Free

namespace Erdos366.Tile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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
open Erdos366.Frob

variable (Z) (I : Sector) (G : Fontaine.Branch v.resPrime E)
open scoped Classical

/-- Decompose an arbitrary floor-tapped kernel input into its literal values. -/
theorem free_kernel (P : BProbe Z.series I (fun i => Over E (T Z L i))) (m : ℕ)
    (hj : j ≤ (place G).e * L)
    (hk : ∀ a : 𝓞 E, a ∈ (place G).asIdeal ^ j → rightO v.resPrime a ∈ ann (action Z E L m) P)
    (W : World Z.series) (x : W.Val (fun _ => ModO E (p^L)))
    (hx : W.Has (Probe.tap 0 : Probe Z.series I _) x)
    (hx0 : ∀ i w, project G hj (x i w) = 0) :
    W.Has (P.pull (overLit Z E L)).raw x := by
  refine BProbe.has_pull.mpr ⟨hx,?_⟩
  let _ := Fintype.ofFinite (ModO E (p^L))
  let S := Finset.univ.filter (fun y => project G hj y = 0)
  let H (y : ModO E (p^L)) : W.Val (fun i => Over E (T Z L i)) :=
    fun i w => if x i w = y then overLit Z E L i y else 0
  have hy : ∀ y ∈ S, W.Has P.raw (H y) := by
    intro y hh
    obtain ⟨a,rfl⟩ := modO_surjective y
    have hh' := (Finset.mem_filter.mp hh).2
    rw [project_mod,Ideal.Quotient.eq_zero_iff_mem] at hh'
    exact free_value Z I P m _ a rfl (hk a hh') W x hx
  have sumHas (s : Finset (ModO E (p^L))) (h : ∀ y ∈ s, W.Has P.raw (H y)) :
      W.Has P.raw (∑ y ∈ s, H y) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact World.has_zero
    | @insert y s hys ih =>
      rw [Finset.sum_insert hys]
      exact (h y (Finset.mem_insert_self ..)).add (ih (fun z hz => h z (Finset.mem_insert_of_mem hz)))
  apply (sumHas S hy).congr
  apply Eventually.of_forall
  intro i
  funext w
  have hh : x i w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx0 i w⟩
  rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem (x i w) hh]
  · simp [H]
  · intro y _ h
    simp [H,Ne.symm h]

end
end Erdos366.Tile
