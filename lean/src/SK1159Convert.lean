import SK1159End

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


open Gauss Real Finset PowerPrice
set_option maxHeartbeats 4700000
set_option maxRecDepth 64000
variable {K B X J Λ : Type} [Field K] [Field B] [Fintype X] [Nonempty X] [Fintype J]
    {ι : J → Type} [∀ j, Fintype (ι j)] (R : Rig K X ι)
    (b : ℕ) (hb : 0 < b) (hs : b^2 ≤ Nat.card X)
    {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (r : ∀ a, D a → Fin (N a+1) → X → K)
    (hr : ∀ a i k x, IsIntegral ℤ (r a i k x))
    (Q : Arena K B) (p : PriceAt B)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S : ℝ)
    (m : (Σ a, D a) → ℝ) (α : ℝ)
    (q : ∀ j, ι j → ℝ)

local notation "auxSlot" => aux1106 (D:=D) (J:=Var X ι) (n:=last999 b) N
local notation "rawTrial" => cut1158 R b hb hs
local notation "w₀" => load1107 N (last999 b) freq t S b (PowerPrice.extend X (PowerPrice.wt q b) 0) m α 0

def signal1159 (j : J) : X → B :=
  R.signal Q.emb (sig (Q.x w₀ ∘ auxSlot)) j

def frozen1159 : Body p.lab X :=
  Body.view p.lab R.tap +
    ∑ e : Σ a, D a, (cut1086 p.lab
      (eval1107 N r Q (last999 b) freq t S b
        (PowerPrice.extend X (PowerPrice.wt q b) 0) m α e) (last999 b) 0).atSite (up (S^2))

omit [Fintype X] [Nonempty X] in
theorem roots1159 (y : Var X ι → ℝ) (e : Σ a, D a) :
    eval1107 N r Q (last999 b) freq t S b y m α e =
      eval1107 N r Q (last999 b) freq t S b
        (PowerPrice.extend X (PowerPrice.wt q b) 0) m α e := by
  unfold eval1107
  congr 1

include hr in
theorem convert1159 (hq : Q.Generic p) (htop : ∀ i, R.top i = S^2)
    (f : J → ℕ → ℝ) (h₀ : ∀ j, f j 0 = 0) :
    let y := PowerPrice.extend X (PowerPrice.wt q b) f
    let w := load1107 N (last999 b) freq t S b y m α 0
    (joint1106 N rawTrial r (last999 b) (S^2) hr).price Q p w =
      (frozen1159 R b N r Q p freq t S m α q +
        ∑ i, (cut1086 p.lab (signal1159 R b N Q freq t S m α q i)
          (last999 b) (f i)).atSite (up (S^2))).cost R.env := by
  intro y w
  have hg : sig (Q.x w ∘ auxSlot) = sig (Q.x w₀ ∘ auxSlot) := by
    funext i j
    rfl
  rw [original1108 N rawTrial r hr Q p (last999 b) freq t S b y m α hq]
  unfold frozen1159
  rw [add_right_comm]
  change Body.cost _ R.env = Body.cost _ R.env
  apply congrArg (fun c : Body p.lab X => c.cost R.env)
  apply congrArg₂ (· + ·)
  · rw [rest1107,Trial.body]
    apply congrArg (Body.view p.lab R.tap + ·)
    refine sum_congr rfl fun i _ => ?_
    have h := auxLeg1159 R b hb hs auxSlot Q p w f hq h₀ (fun _ _ => rfl) i
    rw [hg] at h
    exact congrArg₂ (fun l : Leg p.lab X => fun s => l.atSite (up s)) h (htop i)
  · refine sum_congr rfl fun i _ => ?_
    rw [roots1159 b N r Q freq t S m α q y i]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signal1159
#print axioms Erdos366.Skeleton.Neutral.frozen1159
#print axioms Erdos366.Skeleton.Neutral.roots1159
#print axioms Erdos366.Skeleton.Neutral.convert1159
