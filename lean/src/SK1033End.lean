import SK1032End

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
variable {K U : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


variable {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ j, X j → Z)

variable {D : Type} [Fintype D]
    (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)

open ProbeCalculus.Internal.Ctx
variable {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    (Γ : ProbeCalculus.Internal.Ctx L.series T) (p : ∀ j, T j → X j)

def windowValue1033 (t : ℝ) :=
  (Γ.shift (fun _ => up t)).eval
    (windows1019 I A σ proj ⊥ l (fun k i => h k i+t) f) p

theorem compare1033 [WindowLaws L] (hx : Γ.Local A p)
    (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j))
    (hl : ∀ k i, 0 < l k i) {a b : ℝ} (hab : a ≤ b)
    (ha : Γ.At (fun _ => up (-a)) p) :
    windowValue1033 I A σ proj l h f Γ p b = windowValue1033 I A σ proj l h f Γ p a := by
  have hp := assign1029 (t:=a) hx ha (by simp)
  have he := value1032 I A σ proj l (fun k i => h k i + a) f _ p hp hv hl
    (sub_nonneg.mpr hab)
  rw [ProbeCalculus.Internal.Ctx.shift_shift,show (fun _ : L.ι => up a) + (fun _ => up (b-a)) = (fun _ => up b) from
    funext fun _ => by rw [Pi.add_apply,← up_add,show a + (b-a) = b by ring]] at he
  simp only [add_assoc,show a + (b-a) = b by ring] at he
  exact he

theorem floor1033 [WindowLaws L] (hx : Γ.Local A p)
    (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j))
    (hl : ∀ k i, 0 < l k i) {a b : ℝ}
    (ha : Γ.At (fun _ => up (-a)) p) (hb : Γ.At (fun _ => up (-b)) p) :
    windowValue1033 I A σ proj l h f Γ p a = windowValue1033 I A σ proj l h f Γ p b := by
  rcases le_total a b with h₁|h₁
  · exact (compare1033 I A σ proj l h f Γ p hx hv hl h₁ ha).symm
  · exact compare1033 I A σ proj l h f Γ p hx hv hl h₁ hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.windowValue1033
#print axioms Erdos366.Skeleton.Neutral.compare1033
#print axioms Erdos366.Skeleton.Neutral.floor1033
