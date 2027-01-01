import SK1043End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} 
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : Type} [Finite X] [Nonempty X] {N : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 62000


variable {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ _ : L.ι, X → Z)

variable {D : Type} [Fintype D]
    (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)


theorem ceiling1044 [WindowLaws L] (hl : ∀ k i, 0 < l k i)
    {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx L.series T} {p : ∀ j, T j → X}
    (hp : Γ.Assigns (fun _ => Env.atom I X) p) :
    ∃ B : ℝ, Γ.eval (windows1019 I (fun _ => Env.atom I X) σ proj ⊥ l h f) p ≤
      Asymptotic.const L.U B := by
  obtain ⟨t,ht⟩ := (eventually_all.mpr fun k => eventually_all.mpr fun i =>
    eventually_ge_atTop (max 0 (h k i))).exists
  let A := fun _ : L.ι => Env.atom I X
  have hw : windows1019 I A σ proj ⊥ l h f ≤
      (Read.tap (up t) (fun _ => (id : X → X)) : Read L.series A) := by
    refine sup_le bot_le (Finset.sup_le fun k _ => Finset.sup_le fun i _ => ?_)
    let y := fun j x => L.red j (σ (f k i (proj j x)))
    have hy : ∀ᶠ j in L.U, (A j).Typed I (y j) :=
      .of_forall fun _ => Env.typed_atom
    have hr : Radial 0 (bands1005 l h k i) :=
      ((isBand_Ico (hl k.castSucc i) (l k.succ i)).window_rise 0 (h k i)).toRadial
    have hu : ∀ r, 0 < r → bands1005 l h k i r ≤ t := by
      intro r _
      unfold bands1005 rise
      split
      · exact ht k i
      · exact le_trans (le_max_left ..) (ht k i)
    apply le_trans (Probe.read_mono hy (view_le_tap (c:=Cut.full I) (S:=.id) hr hu))
    refine le_trans (Probe.read_tap (L:=L.series) hy (up t)).le ?_
    exact Read.le_iff.mpr fun W x hx => sees_tap.mpr ⟨hx.assigns,(sees_tap.mp hx).2.map y⟩
  have hb := ProbeCalculus.Internal.Read.tap_ub (L:=L.series) (up t) 0
    (f:=fun _ => (id : X → X)) (I:=I) (A:=A) (.of_forall fun _ => Env.typed_atom) hp
  rw [ProbeCalculus.Internal.Read.tap_zero, ProbeCalculus.Internal.Ctx.eval_bot hp,
    zero_add, Asymptotic.mk_const] at hb
  exact ⟨_, le_trans (ProbeCalculus.Internal.Ctx.eval_mono hp hw) hb⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ceiling1044
