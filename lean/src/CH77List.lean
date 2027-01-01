import CH77Adjoin
namespace Erdos366.LoadGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
open Erdos366.CoordinateGate
open Erdos366.MarkerGate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.BaseChange Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof Erdos366.ShadowHeight
open Erdos366.TapPrice Erdos366.Projection Erdos366.ImageGate Erdos366.SameGate
open Erdos366.DigitMotion (letters)
open Erdos366.BillGate Erdos366.UnderMarkers
open scoped Classical
set_option maxRecDepth 7500
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {β : Type} {G : ℕ}
open Erdos366.ReplaceGate (Held)
open Erdos366.FreshGate (raw)

open Erdos366.RegisterGate
variable {μ : Type} {P : Z.ι → Type}

/-- Every coordinate of every register entry, with its own packet label.
This list keeps multiplicities intact. -/
def positions (d : ℕ) (A : List μ) (R : μ → List (Entry β E)) :=
  A.flatMap fun a => (expand d (R a)).map (Prod.mk a)

theorem covers {A : List μ} {R : μ → List (Entry β E)}
    {a : μ} (ha : a ∈ A) {r : Entry β E} (hr : r ∈ R a) (k : Fin d) :
    (a,r,k) ∈ positions d A R := by
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨(r,k),?_,rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩

def requestAt (Z : ScaledModel v κ) (e : μ → E →+* ℂ_[v.resPrime])
    (B : μ → β → Set (Fin d → 𝓞 E)) (tag : β → Sector) (c : β → ℝ) (ε : ℝ)
    {P : Z.ι → Type} (j : ∀ a i, P i → ∀ l, ↥(B a l)) (b : μ × Entry β E × Fin d) :
    Request Z.series P :=
  Erdos366.RegisterGate.ticket (I := fun z : μ × Entry β E × Fin d => tag z.2.1.leaf)
    (fun z => windowAt Z tag c ε z.2)
    (fun z i w => readRaw Z (e z.1) (B z.1) z.2 i (j z.1 i w)) b

theorem sum_fee (d : ℕ) (A : List μ) (R : μ → List (Entry β E))
    (tag : β → Sector) (ε : ℝ) :
    ((positions d A R).map (fun z => scalarCost tag ε z.2.1)).sum =
      (A.map fun a => capacity d tag ε (R a)).sum := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    unfold positions at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,
      List.map_map]
    exact congrArg (· + _) (sum_expand d tag ε (R a))

theorem sum_seed (A : List μ) (R : μ → List (Entry β E))
    (e : μ → E →+* ℂ_[v.resPrime]) (B : μ → β → Set (Fin d → 𝓞 E))
    (tag : β → Sector) (c : β → ℝ) (ε : ℝ) (j : ∀ a i, P i → ∀ l, ↥(B a l)) :
    seedBill ((positions d A R).map (requestAt Z e B tag c ε j)) =
      (A.map fun a => deductions Z d tag c ε (R a)).sum := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    unfold positions seedBill at *
    rw [List.flatMap_cons,List.map_append,List.map_append,List.sum_append,ih,List.map_cons,
      List.sum_cons,List.map_map,List.map_map]
    rfl

end
end Erdos366.LoadGate
