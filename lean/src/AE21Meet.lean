import AE21Inflate
import AE21Return
import AE21Retract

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

include hn hc hdv hb hw hj in
/-- Spectral 8279–8288. The extra factors do not affect the meet with
a pulled probe. Only the factor c must be coprime to d. -/
theorem graph_meet :
    J.pull b R ⊓ G = (J ⊓ A).pull b R := by
  subst n
  have : NeZero c := ⟨fun h => NeZero.ne (c*d) (by rw [h,zero_mul])⟩
  exact reduce_meet b _ _ (return_onto c hc hd) _ _ _ hj
    (le_trans (forms_floor b _ _ _ _) le_sup_left)
    (smaller_graph b U hd hv hdv a l g w k)
    (return_graph b U c hc hv hdv a l g w k hb hw).le

end
end Erdos366.Primary
