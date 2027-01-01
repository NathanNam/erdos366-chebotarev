import AE21Meet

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
/-- The conditional increment is preserved, even for unequal flag depths. -/
theorem graph_increment :
    (J.pull b R ⊔ G).cap b - (G).cap b = (J ⊔ A).cap b - (A).cap b := by
  have hr : ∀ᶠ j in u, Function.Surjective (R j) :=
    Eventually.of_forall fun _ => coord_onto _ _ (Jets.surj_reduce hd)
  have ha : Probe.tap b ≤ A := le_trans (forms_floor b _ _ _ _) le_sup_left
  have he := congrArg (fun B => Probe.cap B b) (graph_meet b U c hn hc hd hv hdv a l g w k J hb hw hj)
  rw [Probe.cap_pull_of_surjective R _ (le_inf hj ha) hr,price,price,
    Probe.cap_pull_of_surjective R _ hj hr] at he
  exact sub_right_inj.mp he

end
end Erdos366.Primary
