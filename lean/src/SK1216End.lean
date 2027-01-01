import SK1215End
import SK1166Lift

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)
    {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}


abbrev sample1216 (k : M.ι) :=
  (X k × space1203 (p:=p) P₀ M k) × vec1163 P₀ M 0 k

abbrev lab1216 (I : Sector) (A₀ : ∀ k, Env (X k)) (k : M.ι) :=
  ((A₀ k).prod (env1203 (p:=p) P₀ M k)).prod (env1163 I P₀ M 0 k)

def letter1216 (k : M.ι) (z : alphabet998 M P₀ k) : M.B :=
  ι₀ (symbol996 P₀ (M.b k.1) A z)

omit [∀ k, Finite (X k)] [∀ k, Nonempty (X k)] in
theorem liftLetter1216 (I : Sector) (f : ∀ k, X k → alphabet998 M P₀ k)
    (hf : ∀ k, (A₀ k).Typed I (f k)) :
    lifts982 (L:=M) I A₀ (fun k z => letter1216 P₀ M ι₀ k (f k z))
      (fun k z => val1163 P₀ M ι₀ k (f k z)) := by
  unfold lifts982
  rw [M.eventually_iff]
  refine .of_forall fun m => ?_
  have h := eventually_all.mpr fun z => (M.lab m).eventually_mem_S
    (ring997 P₀ (M.b m) A M ι₀ m false z)
  filter_upwards [h] with t ht
  exact ⟨(hf (m,t)).post (letter1216 P₀ M ι₀ (m,t)),fun z => ⟨ht (f (m,t) z),rfl⟩⟩

variable (u₀ u₁ u₂ : M.I → M.B)

def wire1216 (x : ∀ k, X k → M.B) (k : M.ι)
    (z : sample1216 (X:=X) (p:=p) P₀ M k) :=
  u₀ k.1 * x k z.1.1 + (∑ j : ↥p, u₁ k.1 * letter1216 P₀ M ι₀ k (z.1.2 j)) +
    ∑ j : Fin (0+1), u₂ k.1 * letter1216 P₀ M ι₀ k (z.2 j)

include hp in
omit [∀ k, Finite (X k)] [∀ k, Nonempty (X k)] in
theorem lift1216 {x : ∀ k, X k → M.B} {x' : ∀ k, X k → M.R k}
    (hx : lifts982 (L:=M) I A₀ x x')
    (h₀ : ∀ᶠ m in M.u, u₀ m ∈ (M.lab m).O)
    (h₁ : ∀ᶠ m in M.u, u₁ m ∈ (M.lab m).O)
    (h₂ : ∀ᶠ m in M.u, u₂ m ∈ (M.lab m).O) :
    lifts982 (L:=M) I (lab1216 (p:=p) P₀ M I A₀) (wire1216 P₀ M ι₀ u₀ u₁ u₂ x)
      (fun k z => M.red k (u₀ k.1) * x' k z.1.1 +
        mix1205 P₀ M ι₀ (fun j => M.red j (u₁ j.1)) k z.1.2 +
        mix1163 P₀ M ι₀ (fun _ j => M.red j (u₂ j.1)) k z.2) := by
  let B := lab1216 (p:=p) P₀ M I A₀
  have h : lifts982 (L:=M) I B (fun k z => x k z.1.1) (fun k z => x' k z.1.1) := by
    unfold lifts982 at hx ⊢
    filter_upwards [hx] with k h
    exact ⟨fun _ _ e => h.1 e.1.1,fun z => h.2 z.1.1⟩
  have g (j : ↥p) := liftLetter1216 P₀ M ι₀ I (A₀:=B) (fun _ z => z.1.2 j)
    (fun _ _ _ e => e.1.2 j (hp.le j.property))
  have r (j : Fin (0+1)) := liftLetter1216 P₀ M ι₀ I (A₀:=B) (fun _ z => z.2 j)
    (fun _ _ _ e => e.2 j le_rfl)
  exact plus982 I B (plus982 I B (scale982 I B u₀ h₀ h)
    (sum982 I B univ (fun j => scale982 I B u₁ h₁ (g j))))
    (sum982 I B univ (fun j => scale982 I B u₂ h₂ (r j)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sample1216
#print axioms Erdos366.Skeleton.Neutral.lab1216
#print axioms Erdos366.Skeleton.Neutral.letter1216
#print axioms Erdos366.Skeleton.Neutral.liftLetter1216
#print axioms Erdos366.Skeleton.Neutral.wire1216
#print axioms Erdos366.Skeleton.Neutral.lift1216
