import SK1770End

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
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {X Y U ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype U] [Nonempty U] [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {C : Env U} {I : Sector} {H D : ℝ} {p : Erdos366.QuotientTerm.Path A B}
    {q : Erdos366.QuotientTerm.Path B C}
    {t : Tree β δ} {F : δ → Law ι} {z : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {v₀ : FinPlace E} {κ : ℝ} (Z : ScaledModel v₀ κ)

omit [IsGalois ℚ E]

def extends1774 (p : Erdos366.QuotientTerm.Path A B) (s : ℝ) : Prop :=
  ∀ (R : Read Z.series (fun _ => A)) (b : ∀ i, Body (Z.series.lab i) X),
    R.Realizes b →
    ((R.comap (fun _ => p.back) : Read Z.series (fun _ => B)) ⊔ p.read Z.series s).Realizes
      (fun i => p.body (b i) s)

theorem attach1774 (g : Erdos366.CascadeGate.Plan) (A : Env X) (J : Sector)
    (u : X → Vec ι) (H s : ℝ) :
    extends1774 Z (cutPath g A J u H) s := by
  intro R b h
  let Γ := Erdos366.CascadeGate.env g A J ι
  have f := h.comap (B := fun _ => Γ) (f := fun _ => previous g X ι)
    (.of_forall fun _ => Erdos366.CascadeGate.project g A J ι)
  have step {V : Type} (l : Plane) (a : Erdos366.CascadeGate.Stage g X ι → V) :=
    Read.realizes_tap (L := Z.series) (A := fun _ => Γ) (Y := fun _ => V) l (fun _ => a)
  have u₁ := ((step (up (s*g.d₁)) (fun w => diff (reduce g.r ∘ u) w.1)).sup
    (step (s • g.p₁) (fun w => discarded w.1))).sup
    (step (up (s*H)) (fun w => Erdos366.Carry.vector g.r u w.1))
  have u₂ := ((step (up (s*g.d₂)) (diff (reduce g.q ∘ keep))).sup
    (step (s • g.p₂) discarded)).sup (step (up (s*H)) (Erdos366.Carry.vector g.q keep))
  have k := f.sup (u₁.sup u₂)
  have k₁ := k.add_tap_zero (Y := fun _ => Erdos366.Splice.Box ι g.r) (fun _ w => w.1.2.1)
  have k₂ := k₁.add_tap_zero (Y := fun _ => Erdos366.Splice.Box ι g.r) (fun _ w => w.1.2.2)
  have k₃ := k₂.add_tap_zero (Y := fun _ => Erdos366.Splice.Box ι g.q) (fun _ w => w.2.1)
  have k₄ := k₃.add_tap_zero (Y := fun _ => Erdos366.Splice.Box ι g.q) (fun _ w => w.2.2)
  refine k₄.congr (.of_forall fun i => ?_)
  simp only [cutPath, attachPair, Erdos366.Nested.build, Erdos366.Splice.cut, Erdos366.Splice.attach, Splice.base, Splice.pair,
    Body.comap_add, Body.comap_tap, Body.comap_comap, Function.comp_def, add_assoc]
  have order {V : Type 1} [AddCommSemigroup V] (a b c d e f g h i j k : V) :
      k + (j + (i + (h + (a + (b + (c + (d + (e + (f + g))))))))) =
      a + (h + (i + (b + (c + (d + (j + (k + (e + (f + g))))))))) := by
    ac_rfl
  exact order (V := Body (Z.series.lab i) (Erdos366.CascadeGate.Stage g X ι)) _ _ _ _ _ _ _ _ _ _ _

theorem follow1774 {s : ℝ} (hp : extends1774 Z p s) (hq : extends1774 Z q s) :
    extends1774 Z (follow p q) s := by
  intro R b h
  have k := hq _ _ (hp R b h)
  rw [Read.comap_sup (.of_forall fun _ => q.local_map),
    Read.comap_comap (.of_forall fun _ => p.local_map) (.of_forall fun _ => q.local_map),
    sup_assoc] at k
  exact k

theorem layout1774 (a : Erdos366.BaseChange.Layout I D H F r z t p v) (s : ℝ) :
    extends1774 Z p s := by
  induction a with
  | leaf =>
    intro R b h
    simp only [stay, Read.comap_id, sup_bot_eq]
    exact h
  | node _ _ _ _ hp hq =>
    exact follow1774 Z (follow1774 Z hp hq) (attach1774 Z _ _ _ _ _ _)

theorem realizesScale1774 (a : Erdos366.BaseChange.Layout I D H F r z t p v) (s : ℝ) :
    (p.read Z.series s).Realizes (fun i => p.body (tap (Z.series.lab i) 0 id) s) := by
  have z := (Read.realizes_bot (L := Z.series) (A := fun _ => A)).add_tap_zero
    (Y := fun _ => X) (fun _ => id)
  simp only [add_zero] at z
  have w := layout1774 Z a s _ _ z
  rw [Read.comap_bot (.of_forall fun _ => p.local_map),bot_sup_eq] at w
  exact w

theorem realizes1774 (a : Erdos366.BaseChange.Layout I D H F r z t p v) :
    (p.read Z.series 1).Realizes (fun i => p.body (tap (Z.series.lab i) 0 id) 1) :=
  realizesScale1774 Z a 1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extends1774
#print axioms Erdos366.Skeleton.Neutral.attach1774
#print axioms Erdos366.Skeleton.Neutral.follow1774
#print axioms Erdos366.Skeleton.Neutral.layout1774
#print axioms Erdos366.Skeleton.Neutral.realizesScale1774
#print axioms Erdos366.Skeleton.Neutral.realizes1774
