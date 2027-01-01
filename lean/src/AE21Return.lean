import AE21Residue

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

/-- The flag may use any modulus between d and the smaller quotient c*d
in the divisibility order, including both endpoints. -/
theorem return_graph (c : ℕ) [NeZero c] (hc : c.Coprime d) (hv : v ∣ c*d)
    (hdv : d ∣ v) (a : δ → α → 𝓞 E) (l : List δ)
    (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε)
    (hb : ∀ z ∈ I, temp z b ≤ temp z U)
    (hw : ∀ j ∈ k, ∀ z ∈ I, temp z b ≤ temp z (w j)) :
    (graph S I b U hv a l g w k).pull b (fun _ => coord α (embed E c d)) =
      graph S I b U (dvd_refl d) a l g w k := by
  obtain ⟨f,hf⟩ := hdv
  rw [mul_comm] at hf
  subst v
  have : NeZero f := ⟨fun hf => NeZero.ne (f*d) (by rw [hf,zero_mul])⟩
  have hfc := Nat.dvd_of_mul_dvd_mul_right (NeZero.pos d) hv
  obtain ⟨s,hs⟩ := hfc
  have hsc : s ∣ c := by rw [hs]; exact dvd_mul_left ..
  exact graph_pull b U (dvd_refl d) a l g w k hb hw f s hs (Nat.Coprime.of_dvd_left hsc hc) hv

end
end Erdos366.Primary
