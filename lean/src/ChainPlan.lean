import ChainTie

/-! One fixed packet matrix indexed by the final coordinates. Its
readings at individual slots may have different chain certificates.
The leading restrictions are required on the whole tied symmetric
block and on each scalar line. -/
namespace Global366.SlotEnergy.Component.Chain
open SymStep GainLink.Packet Matrix Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K S : Type} [Field K] [NumberField K] [Fintype S]
    {n : ℕ} {x y c d : K} {σ : K →+* ℂ}
    {U : Matrix (Coord n S) (Coord n S) K}

def reading (U : Matrix (Coord n S) (Coord n S) K) (x y c d : K) (g : Aut K) :=
  U * monomials S n d (-y) (-c) x g

theorem recover_packet (g : Aut K) (hd : x*d-y*c = 1) :
    reading U x y c d g * monomials S n x y c d g = U := by
  have h := invert_head S n g (x:=d) (y:=-y) (c:=-c) (d:=x) (by linear_combination hd)
  simp only [neg_neg] at h
  rw [reading, Matrix.mul_assoc,h,Matrix.mul_one]

private theorem det_transfer {I : Type} [Fintype I] {R : Type} [Field R]
    (A : Matrix I I R) (d : DecidableEq I) {e : DecidableEq I}
    (h : @Matrix.det _ e _ _ _ A ≠ 0) : @Matrix.det _ d _ _ _ A ≠ 0 := by
  rw [Subsingleton.elim d e]
  exact h

theorem monomial_nonzero (S : Type) [Fintype S] (n : ℕ) (g : Aut K)
    (hd : x*d-y*c = 1) : ∀ eqD : DecidableEq (Coord n S),
    @Matrix.det _ eqD _ _ _ (monomials S n x y c d g) ≠ 0 := by
  have he : g.symm x * g.symm d - g.symm y * g.symm c = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hd,map_one]
  have h : (monomials S n x y c d g).det ≠ 0 := by
    unfold monomials
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,powerMatrix_det,he,one_pow,one_mul]
    exact one_ne_zero
  exact fun eqD => det_transfer _ eqD h

variable [LinearOrder (Coord n S)] {g : Aut K} {q₀ o : Coord n S → ℕ} {r : Option S → ℕ}

namespace Cert
variable (D : Cert (reading U x y c d g) q₀ o σ)

include D in
theorem packet_free (hd : x*d-y*c = 1) (k : ℕ) :
    LinearIndependent K (atLevel q₀ U.row k) := by
  have h := D.block_free (H:=monomials S n x y c d g) (monomial_nonzero S n g hd _) k
  rwa [recover_packet g hd] at h

theorem packet_adapted (hd : x*d-y*c = 1)
    (ht : ∀ i j, priorities n r i ≤ priorities n r j →
      (D.C * reading U x y c d g) i j = if i = j then 1 else 0) :
    Adapted (priorities n r) U.row q₀ (monomials S n x y c d g).row o := by
  have hb : ∀ i j, priorities n r i ≠ priorities n r j →
      monomials S n x y c d g i j = 0 := by
    intro i j h
    exact mono_other g i j (ne_of_apply_ne r h)
  have h := D.adapted_block (p:=priorities n r) (by
    intro i j hij
    rw [ht _ _ hij]
    by_cases h : i = j <;> simp [h]) hb (monomial_nonzero S n g hd _)
  rwa [recover_packet g hd] at h

/- The actual active minor, before column normalization, read with
the project's inverse monomial basis and any matching. -/
include D in
theorem packet_built (k : ℕ) (e : Active o k ≃ Active q₀ k) :
    Built ((minor (atLevel q₀ U.row k) e
      (fun j => readAt x y c d g j.val)).map σ) := by
  exact D.built_minor k e

end Cert

variable {q : Coord n S → Profile (Aut K)} {f : S → Profile (Aut K)}

/-- All the slot certificates concern readings of the *same* U.
No ordering compatibility is required beyond the explicit tests on
the tied priorities. -/
def plan (hd : x*d-y*c = 1) (hr : Function.Injective r)
    (D : ∀ (g : Aut K) (u : ℝ), 0 < u →
      Cert (reading U x y c d g) (fun i => q i g u) (finalOrders f n g u) σ)
    (ht : ∀ g u (hu : 0 < u) i j, priorities n r i ≤ priorities n r j →
      ((D g u hu).C * reading U x y c d g) i j = if i = j then 1 else 0) :
    Plan x y n q f where
  old := U.row
  r := r
  unique := hr
  c := c
  d := d
  det := hd
  free g u hu k _ := (D g u hu).packet_free hd k
  grades g u hu := (D g u hu).packet_adapted hd (ht g u hu)

end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms recover_packet
#print axioms Cert.packet_free
#print axioms Cert.packet_adapted
#print axioms Cert.packet_built
#print axioms plan
