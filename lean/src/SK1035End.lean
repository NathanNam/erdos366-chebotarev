import SK1034End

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


open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
open ProbeCalculus.Internal.Ctx
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {T : ι → Type}
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx C T}
    {D V F : Type} [Fintype D] {N : ℕ} [Finite V] [Nonempty V] (g : Fin N → D → V → F) (p : ∀ i, T i → V)
set_option maxHeartbeats 10200000
set_option maxRecDepth 47000

abbrev values1035 (g : Fin N → D → V → F) := letters1034 (fun k : Fin N × D => g k.1 k.2)
def actual1035 (j : ι) (z : T j) : values1035 g :=
  assignment1034 (fun k : Fin N × D => g k.1 k.2) (p j z)

omit [Finite V] [Nonempty V] in
theorem assignment1035 (I : Sector) (t S α B : ℝ) (hS : 0 ≤ S) (hb : α ≤ B)
    (hg : ∀ k i, Γ.Typed I (fun j z => g k i (p j z)))
    (ht : ∀ (k : Fin N) i, Γ.At (fun _ => up (clock967 t S k.castSucc - α))
      (fun j z => g k i (p j z))) :
    Γ.Local (fun _ => Env.atom I (values1035 g)) (actual1035 g p) ∧
    Γ.At (fun _ => up (t-(N:ℝ)*S-B)) (actual1035 g p) := by
  let y := fun k : Fin N × D => g k.1 k.2
  refine ⟨local1034 y p I (fun k => hg k.1 k.2), ?_⟩
  refine recover1034 y p (fun k => clock967 t S k.1.castSucc - α) _ ?_ (fun k => ht k.1 k.2)
  intro k
  have hk : (k.1.val:ℝ) ≤ N := by exact_mod_cast k.1.isLt.le
  dsimp only [clock967,Fin.val_castSucc]
  linarith only [hb,mul_le_mul_of_nonneg_right hk hS]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.values1035
#print axioms Erdos366.Skeleton.Neutral.actual1035
#print axioms Erdos366.Skeleton.Neutral.assignment1035
