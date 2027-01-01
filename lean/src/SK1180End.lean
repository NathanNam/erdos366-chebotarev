import SK1179End
import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction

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


open Finset WindowPrice Asymptotic
open scoped BigOperators
attribute [local instance] Tap1162.fy Tap1162.gy Test1162.fx Test1162.nx
set_option maxHeartbeats 9200000
set_option maxRecDepth 90000

structure Full1180 (X : Type) where
  Y : Type
  site : Plane
  f : X → Y

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {ι : Type} {u : Ultrafilter ι} {L : Series u}

def pull1180 (p : Y → X) (s : Full1180 X) : Full1180 Y :=
  ⟨s.Y,s.site,s.f ∘ p⟩

def join1180 (L : Series u) (A : Env X) :
    List (Full1180 X) → Read L (fun _ => A)
  | [] => ⊥
  | s :: t => Read.tap s.site (fun _ => s.f) ⊔ join1180 L A t

theorem comap1180 {p : Y → X} (hp : B.Local A p) (t : List (Full1180 X)) :
    ((join1180 L A t).comap (fun _ => p) : Read L (fun _ => B)) =
      join1180 L B (t.map (pull1180 p)) := by
  have h : ∀ᶠ _ in u.toFilter, B.Local A p := .of_forall fun _ => hp
  induction t with
  | nil => exact Read.comap_bot h
  | cons s t ih =>
    rw [join1180,Read.comap_sup h,Read.comap_tap h,ih]
    rfl

def marked1180 (L : Series u) (a : ℝ) (ts : List (Tap1162 A)) : Read L (fun _ => A) :=
  (ts.map fun t => ((Probe.mask (I := t.c.I) (X := fun _ => t.Y)
      t.c.J 0 (up (max 0 (t.h - a)))).read (fun _ => t.f) :
      Read L (fun _ => A))).toFinset.sup id

def seed1180 (a : ℝ) (ts : List (Tap1162 A)) : ℝ :=
  (ts.map fun t => (t.c.I.mass - t.c.J.mass) * max 0 (t.h - a) * Real.log (Nat.card t.Y)).sum

theorem convert1180 (a : ℝ) (ts : List (Tap1162 A)) :
    ∃ (Z : Type) (fz : Fintype Z) (nz : Nonempty Z) (D : Env Z) (p : Z → X)
      (t : List (Full1180 Z)),
      letI := fz
      letI := nz
      D.Local A p ∧ (∀ q : X → ℝ, (𝔼 z, q (p z)) = 𝔼 x, q x) ∧
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (R : Read L (fun _ => A)),
      ((R.comap (fun _ => p) : Read L (fun _ => D)) ⊔ join1180 L D t).cost =
        (R ⊔ marked1180 L a ts).cost + const u (seed1180 a ts) := by
  induction ts with
  | nil =>
    refine ⟨X,inferInstance,inferInstance,A,id,[],Env.local_id,fun _ => rfl,?_⟩
    intro ι u L R
    simp [Read.comap_id,marked1180,join1180,seed1180]
  | cons s ts ih =>
    obtain ⟨Y,fy,ny,B,p,t,hp,hu,ht⟩ := ih
    let _ := fy
    have : Nonempty Y := ny
    obtain ⟨Z,fz,nz,D,q,g,hq,_,he,hg⟩ := splice1179 (s.typed.comp hp) s.c.le
      (le_max_left 0 (s.h-a))
    let _ := fz
    have : Nonempty Z := nz
    refine ⟨Z,fz,nz,D,p ∘ q,⟨s.Y,up (max 0 (s.h-a)),g⟩ :: t.map (pull1180 q),
      hp.comp hq,fun r => (he (r ∘ p)).trans (hu r),?_⟩
    intro ι u L R
    have h₁ : ∀ᶠ _ in u.toFilter, B.Local A p := .of_forall fun _ => hp
    have h₂ : ∀ᶠ _ in u.toFilter, D.Local B q := .of_forall fun _ => hq
    have h₃ : ∀ᶠ _ in u.toFilter, A.Typed s.c.I s.f := .of_forall fun _ => s.typed
    let P : Probe L s.c.I (fun _ => s.Y) := Probe.mask s.c.J 0 (up (max 0 (s.h-a)))
    let r : Read L (fun _ => A) := P.read (fun _ => s.f)
    have hx : marked1180 L a (s :: ts) = r ⊔ marked1180 L a ts := by
      simp [marked1180,r,P]
    have hy : seed1180 a (s :: ts) =
        (s.c.I.mass-s.c.J.mass)*max 0 (s.h-a)*Real.log (Nat.card s.Y) + seed1180 a ts := by
      simp [seed1180]
    have h := hg ((R.comap (fun _ => p) : Read L (fun _ => B)) ⊔ join1180 L B t)
    have k := ht (R ⊔ r)
    rw [Read.comap_sup h₂,Read.comap_comap h₁ h₂,comap1180 hq] at h
    unfold r at k
    rw [Read.comap_sup h₁,Read.comap_read h₁ h₃] at k
    rw [join1180, sup_comm (Read.tap _ _),← sup_assoc,hx,hy,map_add]
    refine h.trans ?_
    rw [sup_right_comm]
    refine (congrArg (fun x => x + const u
      ((s.c.I.mass-s.c.J.mass)*max 0 (s.h-a)*Real.log (Nat.card s.Y))) k).trans ?_
    rw [sup_assoc,add_assoc,add_comm (const u (seed1180 a ts))]

open OAI.NumberTheory.ExtendedRiemannHypothesis

def view1180 : List (Full1180 X) → View Plane X
  | [] => View.copy 0 id
  | s :: ts => View.copy s.site s.f ⊔ view1180 ts

omit [Fintype X] [Nonempty X] in
theorem zero1180 (ts : List (Full1180 X)) : (view1180 ts).Has 0 id := by
  induction ts with
  | nil => intro x y h; exact h rfl
  | cons s t ih => intro x y h; exact ih h.2

omit [Fintype X] [Nonempty X] in
theorem sep1180 (ts : List (Full1180 X)) : (view1180 ts).Separates := by
  intro x y h
  exact zero1180 ts (h 0)

theorem realize1180 (ts : List (Full1180 X)) :
    (join1180 L A ts).Realizes (fun i => Body.view (L.lab i) (view1180 ts)) := by
  induction ts with
  | nil =>
    rw [join1180,view1180,← Read.tap_zero (fun _ => (id : X → X))]
    exact Read.realizes_tap ..
  | cons s ts ih =>
    simp only [join1180,view1180,Body.view_sup]
    exact (Read.realizes_tap ..).sup ih


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Full1180
#print axioms Erdos366.Skeleton.Neutral.pull1180
#print axioms Erdos366.Skeleton.Neutral.join1180
#print axioms Erdos366.Skeleton.Neutral.comap1180
#print axioms Erdos366.Skeleton.Neutral.marked1180
#print axioms Erdos366.Skeleton.Neutral.seed1180
#print axioms Erdos366.Skeleton.Neutral.convert1180
#print axioms Erdos366.Skeleton.Neutral.view1180
#print axioms Erdos366.Skeleton.Neutral.zero1180
#print axioms Erdos366.Skeleton.Neutral.sep1180
#print axioms Erdos366.Skeleton.Neutral.realize1180
