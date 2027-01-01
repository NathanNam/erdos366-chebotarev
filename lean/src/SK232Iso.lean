import SK232Take
import SK228End
import SK144Background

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


open WindowPrice
variable (p : Plan d G) {C D Y : Type} [Fintype C] [Fintype D] [Fintype Y]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)

local notation "All" => restrictTo d p j
local notation "Left" => restrictTo d p (j ∘ fun c => e (Sum.inl c))
local notation "Right" => restrictTo d p (j ∘ fun b => e (Sum.inr b))

/-- Even if labels repeat, an assignment consists of independently chosen
coordinates indexed by positions. Split those positions along the equivalence. -/
def isolate232 : (All).Ω ≃ ((Left).Ω × (Right).Ω) := by
  refine Equiv.ofBijective (fun w =>
    (take232 d p j (fun c => e (Sum.inl c)) w, take232 d p j (fun b => e (Sum.inr b)) w)) ⟨?_,?_⟩
  · intro w w' hw
    funext i
    rcases i with ⟨a,y⟩
    obtain ⟨c | b, rfl⟩ := e.surjective y
    · exact congrFun (congrArg Prod.fst hw) (a,c)
    · exact congrFun (congrArg Prod.snd hw) (a,b)
  · rintro ⟨u,v⟩
    let T (a : Fin p.A) (y : Y) := (p.pkt a (j y)).Ω
    let x (a : Fin p.A) := fun c : C => u (a,c)
    let z (a : Fin p.A) := fun b : D => v (a,b)
    let w : (All).Ω := fun i => Equiv.piCongrLeft (T i.1) e
      ((Equiv.sumPiEquivProdPi (fun c => T i.1 (e c))).symm (x i.1, z i.1)) i.2
    refine ⟨w, Prod.ext ?_ ?_⟩
    · funext i
      exact Equiv.piCongrLeft_sumInl (T i.1) e (x i.1) (z i.1) i.2
    · funext i
      exact Equiv.piCongrLeft_sumInr (T i.1) e (x i.1) (z i.1) i.2

omit [IsGalois ℚ E] in
theorem isolateEnv232 : (All).env.IsIso ((Left).env.prod (Right).env) (isolate232 d p j e) := by
  intro I u v
  constructor
  · intro h
    exact ⟨local232 d p j (fun c => e (Sum.inl c)) h, local232 d p j (fun b => e (Sum.inr b)) h⟩
  · rintro ⟨h₁,h₂⟩ ⟨a,y⟩
    obtain ⟨c | b, rfl⟩ := e.surjective y
    · exact h₁ (a,c)
    · exact h₂ (a,b)

omit [IsGalois ℚ E] in
/-- Exact additivity of the cold price before subtracting backgrounds. -/
theorem pair232 (sys : WindowPrice.System E)
    (A : WindowPrice.Test E (Left).env) (B : WindowPrice.Test E (Right).env) :
    sys.C.cost (A.pull (local232 d p j (fun c => e (Sum.inl c))) +
      B.pull (local232 d p j (fun b => e (Sum.inr b)))) = sys.C.cost A + sys.C.cost B := by
  let T := A.pull (Env.local_fst (B := (Right).env)) + B.pull Env.local_snd
  have h : T.pull (isolateEnv232 d p j e).local =
      A.pull (local232 d p j (fun c => e (Sum.inl c))) +
      B.pull (local232 d p j (fun b => e (Sum.inr b))) := by
    unfold T
    rw [map_add, pull_twice, pull_twice]
    rfl
  rw [← h]
  exact (sys.C_transfer.cost_iso (isolateEnv232 d p j e) T).trans
    (sys.C_transfer.cost_prod A B)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.isolate232
#print axioms Erdos366.Skeleton.Neutral.isolateEnv232
#print axioms Erdos366.Skeleton.Neutral.pair232
