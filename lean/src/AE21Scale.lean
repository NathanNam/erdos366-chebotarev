import AE21Gain

namespace Erdos366.Primary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Prefix
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
open Erdos366.Diagonal
variable {E : Type} [Field E] [NumberField E] {d n v : ℕ} [NeZero d] [NeZero n] [NeZero v]
  {α : Type} [Fintype α] {δ ε : Type} (b U : Plane)
variable (c : ℕ) (hn : n = c*d) (hc : c.Coprime d)
  (hd : d ∣ n) (hv : v ∣ n) (hdv : d ∣ v)
  (a : δ → α → 𝓞 E) (l : List δ)
  (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε)
  (J : Probe S I (fun _ => α → ModO E d))
  (hb : ∀ z ∈ I, temp z b ≤ temp z U)
  (hw : ∀ j ∈ k, ∀ z ∈ I, temp z b ≤ temp z (w j))
  (hj : Probe.tap b ≤ J)
local notation "R" => (fun _ : ι => coord α (red E hd))
local notation "G" => graph S I b U hv a l g w k
local notation "A" => graph S I b U (dvd_refl d) a l g w k

open Erdos366.Scalar
include hn hc hdv hb hw in
/-- The two terms in the prefix calculation can now both be evaluated
on the same quotient. The multiplier P need not be invertible there. -/
theorem scaled_gap (P : ℕ) :
    (J.pull b (times (fun _ => α → ModO E d) P)).cap b -
       ((((J.pull b R).pull b (times (fun _ => α → ModO E n) P)) ⊔ G).cap b - (G).cap b) =
    ((J.pull b (times (fun _ => α → ModO E d) P)) ⊓ A).cap b := by
  rw [times_natural,graph_increment b U c hn hc hd hv hdv a l g w k _ hb hw
    (Probe.tap_le_pull _ _ _),price]

end
end Erdos366.Primary
