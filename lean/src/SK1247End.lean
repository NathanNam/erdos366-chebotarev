import SK1246End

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
set_option maxHeartbeats 250000
set_option maxRecDepth 2500
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X D Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A₀ : ∀ k, Env (X k)}

structure Fresh1247 (C : Series u) (X Y : ι → Type)
    [∀ k, Finite (X k)] [∀ k, Finite (Y k)] where
  env : ∀ k, Env (Y k)
  taps : ∀ k, Body (C.lab k) (Y k)
  extra : ∀ k, Body (C.lab k) (X k × Y k)
  sep : ∀ᶠ k in u, (taps k).Sep

variable (B : Fresh1247 C X Y) (Γ : ProbeCalculus.Internal.Ctx C D) (p : ∀ k, D k → X k)

def arrays1247 : ProbeCalculus.Internal.Ctx C Y := ⟨B.env,B.taps,B.sep⟩

def attach1247 :=
  (Γ.prod (arrays1247 B)).more (fun k => (B.extra k).comap (fun z => (p k z.1,z.2)))

omit [∀ k, Nonempty (X k)] in
theorem extension1247 : Γ.Ext (attach1247 B Γ p) (fun _ => Prod.fst) := by
  have h : Γ.Ext (Γ.prod (arrays1247 B)) (fun _ => Prod.fst) :=
    ⟨.of_forall fun _ => Env.local_fst,
      .of_forall fun k => ⟨(B.taps k).comap Prod.snd,rfl⟩⟩
  exact h.trans ((Γ.prod (arrays1247 B)).more_ext
    (fun k => (B.extra k).comap (fun z => (p k z.1,z.2))))

def amount1247 (R : Read C A₀) : Asymptotic u := Γ.price + Γ.eval R p

theorem invariant1247 {H : ι → Type} [∀ k, Finite (H k)] [∀ k, Nonempty (H k)]
    {Δ : ProbeCalculus.Internal.Ctx C H} {e : ∀ k, H k ≃ D k}
    (h : Γ.Iso Δ e) (R : Read C A₀) :
    amount1247 Δ (fun k z => p k (e k z)) R = amount1247 Γ p R := by
  let W : ProbeCalculus.Internal.Read C A₀ := R
  exact congrArg₂ (· + ·) h.price (h.inc W.rep.P (fun k z => W.rep.f k (p k z)))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Fresh1247
#print axioms Erdos366.Skeleton.Neutral.arrays1247
#print axioms Erdos366.Skeleton.Neutral.attach1247
#print axioms Erdos366.Skeleton.Neutral.extension1247
#print axioms Erdos366.Skeleton.Neutral.amount1247
#print axioms Erdos366.Skeleton.Neutral.invariant1247
