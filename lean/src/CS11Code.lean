import CS11Account
namespace Erdos366.TwoCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {c b : Family X} {e : ℝ}

/-- The scalar test has already been chosen. Permit an arbitrary
common starting body holding the floor on the entire assignment. -/
def Covers (L : ScaledModel v κ) (A : Env X) (c b : Family X) (e : ℝ) :=
  ∀ Γ : Ctx L.series (fun _ => X), Γ.A = (fun _ => A) →
    (∀ i, Holds (Γ.b i) (tap (L.series.lab i) 0 id)) →
    Chain (Γ.more (fun i => c (L.series.lab i)))
      (Γ.more (fun i => b (L.series.lab i))) (fun _ => id) (Asymptotic.const L.U e)

variable {V : Type} {f : X → V} {I : Sector} {L : ScaledModel v κ}

omit [Nonempty X] in
theorem floor_map {P : PriceModel} {a : Body P X}
    (h : Holds a (tap P 0 id)) (f : X → V) : Holds a (tap P 0 f) :=
  h.mono (tap_mono _ _ fun _ _ g => congrArg f g)

theorem Covers.floor (h : Covers L A c b e) (f : X → V) :
    Covers L A c (fun P => b P + tap P 0 f) e := by
  intro Γ a z
  have eq : Γ.more (fun i => b (L.series.lab i) + tap (L.series.lab i) 0 f) =
      Γ.more (fun i => b (L.series.lab i)) := by
    apply Ctx.ext
    · rfl
    funext i
    simp only [Ctx.more_b,← add_assoc]
    exact ((floor_map (z i) f).right _).eq
  rw [eq]
  exact h Γ a z

theorem Covers.scalar (h : Covers L A c b e) (f : X → V) (d : ℝ) :
    Covers L A (fun P => c P + tap P (up d) f)
      (fun P => b P + tap P (up d) f) e := by
  intro Γ a z
  have p := h (Γ.more (fun i => tap (L.series.lab i) (up d) f)) a
    (fun i => (z i).right _)
  rw [Ctx.more_more,Ctx.more_more] at p
  simp only [add_comm (tap _ (up d) f)] at p
  exact p

theorem Covers.sloped [Fintype V] [Nonempty V] {P : Plane} {D : ℝ}
    (h : Covers L A c b e) (t : A.Typed I f)
    (w : (I.w {0,P} - I.dot 0) * Real.log (Fintype.card V) ≤ D) :
    Covers L A c (fun U => b U + tap U P f) (e+D) := by
  intro Γ a z
  have m := add_tilt (f := fun _ => f) (h Γ a z)
    (.of_forall fun i => by simp only [Ctx.more_A,a]; exact t)
    (.of_forall fun i => (floor_map (z i) f).right _) w
  rw [Ctx.more_more] at m
  rw [map_add]
  exact m

/-- The scalar code and all its labels precede the place, temperature,
laboratory, starting body and subsequent observations. -/
theorem Account.code (h : Account A b e) (E : Type) [Field E] [NumberField E] :
    ∃ (B : Test E A) (c : Family X), B.Taps ∧
      ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ),
        (B.read L).Realizes (fun i => c (L.series.lab i)) ∧ Covers L A c b e := by
  induction h with
  | zero =>
    refine ⟨0,fun _ => 0,Test.all_zero _,?_⟩
    intro v κ L
    rw [Test.read_zero]
    refine ⟨Internal.Read.realizes_bot,?_⟩
    intro Γ _ _
    rw [map_zero]
    exact .start
  | floor _ f ih =>
    obtain ⟨B,g,H,m⟩ := ih
    exact ⟨B,g,H,fun L => ⟨(m L).1,(m L).2.floor f⟩⟩
  | @scalar b e _ V I f t d ih =>
    obtain ⟨B,g,H,m⟩ := ih
    obtain ⟨q⟩ := table_exists E t
    refine ⟨B + q.test d,fun P => g P + tap P (up d) f,
      (Test.all_add _ _ _).mpr ⟨H,q.taps _⟩,?_⟩
    intro v κ L
    rw [Test.read_add]
    exact ⟨(m L).1.sup (q.realizes L d),(m L).2.scalar f d⟩
  | sloped _ t w ih =>
    obtain ⟨B,g,H,m⟩ := ih
    exact ⟨B,g,H,fun L => ⟨(m L).1,(m L).2.sloped t w⟩⟩

end
end Erdos366.TwoCuts
