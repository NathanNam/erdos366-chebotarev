import CR11Background
namespace Erdos366.FixedTaps
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BillIdentity WindowPrice
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {β K X : Type} {G : ℕ} {tag : β → Sector} {c : β → ℝ} {ε : ℝ}
    {A : Env X} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}

/-- Fixed integer values at the coordinates. We allow the actual
leaf sets, contexts and projection maps to vary with the laboratory. -/
structure Plan {E : Type} [Field E] [NumberField E] {β K X : Type}
    (A : Env X) (G : ℕ) (tag : β → Sector) (c : β → ℝ) (ε : ℝ)
    (R₀ : K → List (Entry β E)) (R : List (Entry β E)) where
  coord : K → β → X → Fin (batch G) → 𝓞 E
  typed : ∀ a l k, A.Typed (tag l) (fun x => coord a l x k)
  pos : ∀ l, 0 < c l
  width : ∀ a, ∀ z ∈ expand (batch G) (R₀ a ++ R),
    c z.1.leaf * z.1.lo * Real.exp (-ε) < c z.1.leaf * z.1.hi * Real.exp ε

def Plan.mark (p : Plan A G tag c ε R₀ R) (a : K)
    (z : {z // z ∈ expand (batch G) (R₀ a ++ R)}) : Mark E A :=
  fixedMark (A := A) (tag := tag) (c := c) (ε := ε)
    (F := fun _ => Set.univ)
    (fun x l => ⟨p.coord a l x,Set.mem_univ _⟩)
    z.val.1 z.val.2 (p.typed _ _ _) (p.pos _) (p.width _ _ z.property)

def Plan.marks (p : Plan A G tag c ε R₀ R) (order : List K) : List (Mark E A) :=
  order.flatMap fun a => (expand (batch G) (R₀ a ++ R)).attach.map (p.mark a)

variable [Fintype β]

/-- Equality of complete request lists, with order and repetitions.
Only the displayed coordinates of the leaves have to commute. -/
theorem schedule_eq (L : ScaledModel v κ) {P Q : L.ι → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx L.series P}
    (p : Plan A G tag c ε R₀ R) (leaves : K → LeafData E G tag Γ)
    (order : List K) (u : ∀ i, Q i → P i) (j : ∀ i, Q i → X)
    (agree : ∀ a ∈ order, ∀ z ∈ expand (batch G) (R₀ a ++ R), ∀ i (q : Q i),
      (((leaves a).f i (u i q)) z.1.leaf).val z.2 = p.coord a z.1.leaf (j i q) z.2) :
    (schedule L leaves c ε R₀ R order).map (Erdos366.ReadingGate.along u) =
      askAt L (p.marks order) j := by
  induction order with
  | nil => rfl
  | cons a order ih =>
    have tail := ih (fun w hw => agree w (List.mem_cons_of_mem _ hw))
    unfold schedule askAt Plan.marks at *
    rw [List.flatMap_cons,List.map_append,List.flatMap_cons,List.map_append,List.map_append,tail]
    congr 1
    simp only [requests, List.map_map]
    rw [← List.attach_map_val (l := expand (batch G) (R₀ a ++ R))]
    apply List.map_congr_left
    intro z _
    let r := z.val.1
    let k := z.val.2
    have e :
        (fun i (q : Q i) => readRaw L (incl v) (leaves a).L (r,k) i ((leaves a).f i (u i q))) =
        fun i q => L.glob i (RingOfIntegers.mapRingHom r.aut.toRingHom
          (p.coord a r.leaf (j i q) k)) := by
      funext i q
      unfold readRaw
      rw [SplitDigits.actual]
      exact congrArg (fun x => L.glob i (RingOfIntegers.mapRingHom r.aut.toRingHom x))
        (agree a List.mem_cons_self z.val z.property i q)
    exact congrArg (fun f : ∀ i, Q i → L.R i =>
      (⟨L.R,raw (windowAt L tag c ε (r,k)),f⟩ : Request L.series Q)) e

end
end Erdos366.FixedTaps
