import SK1247End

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


open Finset Asymptotic ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X D Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A₀ : ∀ k, Env (X k)}

variable {J : Type} [Fintype J] {N : J → ι → Type} [∀ j k, Finite (N j k)]
    [∀ j k, Nonempty (N j k)] (B : ∀ j, Fresh1247 C X (N j))
    (Γ : ProbeCalculus.Internal.Ctx C D) (p : ∀ k, D k → X k)

def joined1248 : Fresh1247 C X (fun k => ∀ j, N j k) where
  env k := Env.pi fun j => (B j).env k
  taps k := ∑ j, ((B j).taps k).comap (fun z => z j)
  extra k := ∑ j, ((B j).extra k).comap (fun z => (z.1,z.2 j))
  sep := (eventually_all.mpr (fun j => (B j).sep)).mono fun k h =>
    Body.sep_pi (Y:=fun j => N j k) (b:=fun j => (B j).taps k) h

theorem empty1248 [IsEmpty J] (W : Read C A₀) :
    amount1247 (attach1247 (joined1248 B) Γ p) (fun k z => p k z.1) W =
      amount1247 Γ p W := by
  let e := fun k => Equiv.prodUnique (D k) (∀ j, N j k)
  have h : Γ.Iso (attach1247 (joined1248 B) Γ p) e := by
    constructor
    · exact .of_forall fun _ _ _ _ => ⟨fun h => h.1,fun h => ⟨h,fun j => isEmptyElim j⟩⟩
    exact .of_forall fun k => by simp only [attach1247,arrays1247,joined1248,more_b,prod_b,Fintype.sum_empty,
      Body.comap_zero,add_zero]; rfl
  exact invariant1247 Γ p h W


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joined1248
#print axioms Erdos366.Skeleton.Neutral.empty1248
