import BlockIndex
import BlockCert

/-! The matrix, all scalar residual positions and the mask are fixed
before choosing the incoming slot orders. Unselected fibers act by
identity. Their extra scalar rows can be given order zero. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Matrix Chain Volume GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

abbrev Orders (n t : ℕ) := Fin (n+1) → Lines t → ℕ
abbrev Mask (n : ℕ) := Fin (n+1) → Bool
variable {n t : ℕ} {up : Bool} {K : Type} [Field K]

def schedule (t : ℕ) (up on : Bool) := if on then branch t up else []

theorem valid (t : ℕ) (up on : Bool) : Valid [] (schedule t up on) := by
  cases on
  · exact True.intro
  · exact branch_valid t up

def system (K : Type) [Field K] (n t : ℕ) (up : Bool) (sel : Mask n) :=
  pack (layout n t up) (fun i => full K (schedule t up (sel i)))

def incoming (up : Bool) (q : Orders n t) := gather (layout n t up) q

def outgoing (up : Bool) (sel : Mask n) (q : Orders n t) :=
  gather (layout n t up) (fun i => orders (q i) (schedule t up (sel i)))

def update (up on : Bool) (u : Lines t → ℕ) :=
  if on then
    if up then max (u (v t)) (sourceOrder t up u)
    else min (u (v t)) (sourceOrder t up u)
  else u (Chain.keep t up)

theorem survives (up : Bool) (sel : Mask n) (q : Orders n t) (i : Fin (n+1)) :
    outgoing up sel q (.inl i) = update up (sel i) (q i) := by
  change orders (q i) (schedule t up (sel i)) (Chain.keep t up) = _
  cases sel i
  · rfl
  · exact kept_order t up (q i)

theorem leaves (up : Bool) (sel : Mask n) (q : Orders n t) (r : Residue n t up) :
    outgoing up sel q (.inr r) = orders (q r.2) (schedule t up (sel r.2)) r.1.val := rfl

theorem tied (σ : K →+* ℂ) (up : Bool) (sel : Mask n) (q : Orders n t) :
    letI : LinearOrder (Positions n t up) := positionOrder n t up
    ∃ D : Cert (system K n t up sel) (incoming up q) (outgoing up sel q) σ,
      ∀ a b, priorities n (priority n t up) a ≤ priorities n (priority n t up) b →
        (D.C * system K n t up sel) a b = if a = b then 1 else 0 := by
  let _ : LinearOrder (Positions n t up) := positionOrder n t up
  choose D _ using fun i => certificate σ (q i) _ (valid t up (sel i))
  let p := layout n t up
  refine ⟨combine p D (order_line n t up),?_⟩
  intro a b hab
  refine (pack_lead p D a b (priority_line n t up a b hab)).trans ?_
  by_cases he : a = b <;> simp [he]

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms survives
#print axioms leaves
#print axioms tied
