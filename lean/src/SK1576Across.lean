import SK1546Cell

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


open Erdos366.BaseChange Erdos366.TwoCuts
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 390000
set_option maxRecDepth 17000
omit [IsGalois ℚ E]
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {f : X → Y} {b : Family Y} {e : ℝ}

theorem addTap1576 {c : Family X} {V : Type} (l : Plane) (g : X → V)
    (h : ∃ P : Read Z.series (fun _ => A), P.Realizes (fun i => c (Z.series.lab i))) :
    ∃ P : Read Z.series (fun _ => A), P.Realizes
      (fun i => c (Z.series.lab i) + Body.tap (Z.series.lab i) l g) := by
  obtain ⟨T,hT⟩ := h
  have hR := Read.realizes_tap (L := Z.series) (A := fun _ => A)
    (Y := fun _ => V) l (fun _ => g)
  exact ⟨_,hT.sup hR⟩

omit [Nonempty Y] in
theorem realize1576 (hf : A.Local B f) (ha : Account B b e) :
    ∃ P : Read Z.series (fun _ => A), P.Realizes
      (fun i => (b (Z.series.lab i)).comap f) := by
  have build {c : Family X} {u : ℝ} (h : Account A c u) :
      ∃ P : Read Z.series (fun _ => A), P.Realizes (fun i => c (Z.series.lab i)) := by
    induction h with
    | zero => exact ⟨⊥, Read.realizes_bot (L := Z.series) (A := fun _ => A)⟩
    | @floor c _ _ _ g ih => exact addTap1576 Z (A:=A) (c:=c) 0 g ih
    | @scalar c _ _ _ _ g _ l ih => exact addTap1576 Z (A:=A) (c:=c) (up l) g ih
    | @sloped c _ _ _ _ _ _ g _ l _ _ ih => exact addTap1576 Z (A:=A) (c:=c) l g ih
  exact build (c := fun L => (b L).comap f) (u:=e) (ha.pull hf)

theorem generic1576 (R : Read Z.series (fun _ => A)) {D : Z.ι → Type}
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx Z.series D} {x : ∀ i, D i → X}
    (hx : Γ.Assigns (fun _ => A) x) :
    (canonical Γ).Sees R (sample Γ x) ↔ Γ.Fills R.rep x := by
  let Q : Internal.Read Z.series (fun _ => A) := R
  change (Internal.World.ofCtx Γ).Sees Q (fun i u => x i (Internal.World.generic Γ i u)) ↔ Γ.Fills Q.rep x
  conv_lhs => rw [← Internal.Read.mk_rep Q]
  rw [Internal.World.sees_mk, and_iff_right (Internal.World.generic_assigns hx)]
  exact Internal.World.generic_supplies (Γ := Γ) (P := Q.rep.P) (x := fun i u => Q.rep.f i (x i u))

theorem across1576 (hf : A.Local B f)
    (hb : ∀ i, (actual Z B b).b i = b (Z.series.lab i))
    (P R S : Read Z.series (fun _ => A))
    (hp : P.Realizes (fun i => (b (Z.series.lab i)).comap f)) (hle : P ≤ R)
    (supply : ∀ {D : Z.ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Γ : Ctx Z.series D) (x : ∀ i, D i → X),
      Γ.Assigns (fun _ => A) x → (actual Z B b).Ext Γ (fun i => f ∘ x i) →
      (canonical Γ).Sees R (sample Γ x) → (canonical Γ).Sees S (sample Γ x)) :
    S ≤ R := by
  let R' : Internal.Read Z.series (fun _ => A) := R
  let P' : Internal.Read Z.series (fun _ => A) := P
  let S' : Internal.Read Z.series (fun _ => A) := S
  have he : P' ≤ R' := hle
  have hz : P'.Realizes (fun i => (b (Z.series.lab i)).comap f) := hp
  change S' ≤ R'
  rw [← Internal.Read.mk_rep S', ← Internal.Read.mk_rep R', Internal.Read.mk_le_iff]
  intro D _ _ Γ x hx hR D' _ _ Δ j hj
  let y := fun i => x i ∘ j i
  have hy : Δ.Assigns (fun _ => A) y := hx.ext hj
  have k : Δ.Fills R'.rep y := hR.ext hj
  let body := fun i => (b (Z.series.lab i)).comap (f ∘ y i)
  let Θ := Δ.more body
  have e₁ : Δ.Ext Θ (fun _ => id) := Δ.more_ext body
  have e₂ : (actual Z B b).Ext Θ (fun i => f ∘ y i) := by
    constructor
    · exact hy.1.mono fun _ h => hf.comp h
    · refine .of_forall fun i => ⟨Δ.b i,?_⟩
      rw [hb]
      exact add_comm _ _
  have hw : Θ.Assigns (fun _ => A) y := hy.ext e₁
  have z := (generic1576 Z S hw).mp
    (supply Θ y hw e₂ ((generic1576 Z R hw).mpr (k.ext e₁)))
  change Δ.eval S' y = 0
  refine le_antisymm ?_ (Δ.eval_nonneg _ _)
  have ub := Internal.Ctx.eval_mono hy (le_sup_right : S' ≤ P' ⊔ S')
  rw [hz.eval_sup hy S'] at ub
  simp only [Body.comap_comap] at ub
  have pzero : Δ.eval P' y ≤ 0 := (Internal.Ctx.eval_mono hy he).trans_eq k.inc
  have qzero : Θ.eval S' y = 0 := z.inc
  exact ub.trans (add_nonpos pzero qzero.le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.addTap1576
#print axioms Erdos366.Skeleton.Neutral.realize1576
#print axioms Erdos366.Skeleton.Neutral.generic1576
#print axioms Erdos366.Skeleton.Neutral.across1576
