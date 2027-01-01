import SK1106End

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


open Gauss Finset Real PowerPrice
set_option maxHeartbeats 1850000
set_option maxRecDepth 64000
variable {Λ X K B J : Type} {D : Λ → Type} [Field K] [Field B] (N : Λ → ℕ)
    [Fintype Λ] [∀ a, Fintype (D a)] [Finite J] [Finite X]
    (T : Trial K J X)
    (r : ∀ a, D a → Fin (N a+1) → X → K) (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))
    (Q : Arena K B) (p : PriceAt B) (n : ℕ)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S b : ℝ)
    (y : J → ℝ) (m : (Σ a, D a) → ℝ) (α : ℝ)

def load1107 (ε : ℝ) : Layout1106 D N J n → ℝ :=
  common1076 freq t S b ε y (fee1106 m α b)

def rest1107 :=
  (embed1105 T (aux1106 (D:=D) (n:=n) N)).body Q p (load1107 N n freq t S b y m α 0)

def eval1107 (e : Σ a, D a) :=
  input1095 (roots1098 N Q freq t S b 0 y (fee1106 (n:=n) m α b) e.1 e.2)
    (fun k u => Q.emb (r e.1 e.2 k u))

include hr in
theorem body1107 (hq : Q.Generic p) (ε : ℝ) :
    (joint1106 N T r n (S^2) hr).body Q p (load1107 N n freq t S b y m α ε) =
    rest1107 N T Q p n freq t S b y m α +
      ∑ e : Σ a, D a, (cut1086 p.lab (eval1107 N r Q n freq t S b y m α e)
        n (charges m α b ε e)).atSite (up (S^2)) := by
  rw [joint1106,appendBody1104]
  apply congrArg₂ (· + ·)
  · exact sameBody1105 T (aux1106 N) Q p (fun _ => rfl)
  · apply sum_congr rfl
    intro e _
    let w := load1107 N n freq t S b y m α ε
    have hw : ∀ i (k : Fin (n+1)), k.val ≠ 0 →
        w (mark1106 N i k) = charges m α b ε i k.val := fun _ _ _ => rfl
    have hl := leg1103 T.env T.tap (fun _ _ => T.sep _ _) (fun i : Σ a, D a => N i.1)
      (path1106 N) (fun i => r i.1 i.2) (fun i => hr i.1 i.2) (mark1106 N)
      (S^2) Q p w (charges m α b ε) hq (fun i => charges_zero ..) hw e
    have he : Q.x w ∘ path1106 N e =
        roots1098 N Q freq t S b 0 y (fee1106 (n:=n) m α b) e.1 e.2 := by
      rw [← same1098 N Q freq t S b ε y (fee1106 (n:=n) m α b)]
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ k => simp only [Function.comp_apply,path1106,roots1098,Fin.cases_succ]; rfl
    rw [he] at hl
    exact congrArg (fun l : Leg p.lab X => l.atSite (up (S^2))) hl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.load1107
#print axioms Erdos366.Skeleton.Neutral.rest1107
#print axioms Erdos366.Skeleton.Neutral.eval1107
#print axioms Erdos366.Skeleton.Neutral.body1107
