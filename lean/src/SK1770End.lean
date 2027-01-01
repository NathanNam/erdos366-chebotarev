import SK1552End
import CS11Shadow
import BV78Read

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


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.TapPrice Erdos366.RemovalGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {X Y ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H D s : ℝ} {p : Erdos366.QuotientTerm.Path A B}
    {t : Tree β δ} {F : δ → Law ι} {z : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}
    {v₀ : FinPlace E} {κ : ℝ}

omit [IsGalois ℚ E] in
theorem shadowMatch1770 (Z : ScaledModel v₀ κ)
    (a : Erdos366.BaseChange.Layout I D H F r z t p v)
    (hD : 1 ≤ D) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A z a₀ t)
    (hs : 0 ≤ s)
    {U : Z.ι → Type} [∀ i, Finite (U i)] [∀ i, AddCommGroup (U i)]
    {m : δ → ∀ i, U i →+ U i →+ U i} {φ : ∀ i, Vec ι →+ U i}
    {h : ℝ} (ha : 0 ≤ h) (hh : h * 3^depth t ≤ 3*(s*H)) (hf : Compatible F φ m) :
    Erdos366.TapPrice.Matches (Erdos366.TwoCuts.actual Z B (fun P => p.body (tap P 0 id) s))
      I m (Erdos366.TapPrice.inputs φ z (fun _ => p.back)) t h (fun i => φ i ∘ v) := by
  intro J _ _ Ξ l e w hw
  have upper : (Erdos366.TwoCuts.actual Z B (fun P => p.body (tap P 0 id) s)).Assigns
      (fun _ => B) (fun _ => id) :=
    (Ctx.assigns_base Z.series (fun _ => B)).ext (Ctx.more_ext _ _)
  have body : HasBody Ξ l (fun i => p.body (tap (Z.series.lab i) 0 id) s) :=
    (split_body (b := (Ctx.base Z.series (fun _ => B)).b)
      (c := fun i => p.body (tap (Z.series.lab i) 0 id) s) (Γ := Ξ) (f := l) e.more).2
  have hi : AtZero Ξ (fun i => p.back ∘ l i) :=
    (upper.ext e).2.map (fun _ => p.back)
  have obs := ((visible a Ξ l s (fun i => tap (Z.series.lab i) 0 id)
    (upper.ext e).1 body).2 hi).2
  have cover := observed_covers ht hx (Erdos366.BaseChange.valid a hD hH ht hx).2.2 hs obs φ m hf
  refine apply_cover cover ?_ (hw.2 Ξ.ext_refl) ha hh
  intro n
  exact .of_forall fun _ => rfl

variable {R : Type} [Ring R] {u : Tree β Unit}

omit [IsGalois ℚ E] in
theorem treeShadow1770 (Z : ScaledModel v₀ κ) (f : Vec ι ≃+ R)
    (a : Erdos366.BaseChange.Layout I D H (fun _ => coordinates f) r z u p v)
    (hD : 1 ≤ D) (hH : 0 ≤ H) (ht : Ordered I u) (hx : Inputs A z a₀ u)
    (hs : 0 ≤ s) {b : ℝ} (hb : b * 3^depth u ≤ 3*(s*H)) :
    Shadow (Erdos366.TwoCuts.actual Z B (fun P => p.body (tap P 0 id) s))
      I (fun n _ => f ∘ z n ∘ p.back) u b (fun _ => f ∘ v) := by
  have upper : (Erdos366.TwoCuts.actual Z B (fun P => p.body (tap P 0 id) s)).Assigns
      (fun _ => B) (fun _ => id) :=
    (Ctx.assigns_base Z.series (fun _ => B)).ext (Ctx.more_ext _ _)
  refine ⟨Set.range (f ∘ v),Set.finite_range _,?_,upper.2.map (fun _ => f ∘ v),
    fun _ w => ⟨w,rfl⟩,?_⟩
  · exact .of_forall fun _ => (Erdos366.BaseChange.valid a hD hH ht hx).1.post f
  intro U _ _ φ h₀ ha hz
  have hh : h₀ * 3^depth u ≤ 3 * (s*H) :=
    (mul_le_mul_of_nonneg_right hz (by positivity)).trans hb
  intro J _ _ Ω l e w sw
  exact shadowMatch1770 Z a hD hH ht hx hs ha hh (ring_rule f φ) e w sw

omit [IsGalois ℚ E] in
theorem through1770 (Z : ScaledModel v₀ κ) (f : Vec ι ≃+ R)
    (a : Erdos366.BaseChange.Layout I D H (fun _ => coordinates f) r z u p v)
    (hD : 1 ≤ D) (hH : 0 ≤ H) (ht : Ordered I u) (hx : Inputs A z a₀ u)
    (hs : 0 ≤ s) {b : ℝ} (ha : 0 ≤ b) (hb : b * 3^depth u ≤ 3*(s*H))
    {W : World Z.series} {w : W.Val (fun _ => Y)} (hw : W.Sees (p.read Z.series s) w) :
    W.Typed (rootSector u) (fun i d => f (v (w i d))) ∧
    Erdos366.ImageGate.Through W I u
      (fun n i d => f (z n (p.back (w i d)))) (fun i d => f (v (w i d))) b := by
  have h := Erdos366.BaseChange.valid a hD hH ht hx
  refine ⟨hw.assigns.typed (f := fun _ => f ∘ v) (.of_forall fun _ => h.1.post f),?_⟩
  intro U _ _ φ
  have Q := observed_covers ht hx h.2.2 hs hw (reduced f φ)
    (fun _ _ => AddMonoidHom.mul) (ring_rule f φ)
  exact ⟨Q.2.1 ⟨_,Z.tendsto_b.comp Z.tendsto_fst⟩,fun y hy => Q.1 y hy b ha hb,Q.2.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shadowMatch1770
#print axioms Erdos366.Skeleton.Neutral.treeShadow1770
#print axioms Erdos366.Skeleton.Neutral.through1770
