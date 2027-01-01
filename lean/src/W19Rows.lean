import W19Encode
import W19BasisMatrix

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
    {ι : Type} {m : ℕ}

/-- One output coordinate in S, prior to expanding in the integral basis. -/
def singleRow {S : Type} [CommRing S] (P : ℕ) (a : ι → Fin m → S) (i : ι) :
    Col S m →ₗ[S] Col S 1 :=
  (P:S) • rowMap (fun _ : Fin 1 => a i)

/-- Multiplication by a scalar becomes a square matrix on one copy of the
integral basis. Its reduced range is exactly the corresponding principal ideal. -/
theorem scalar_dvd (x : Tilt p) (L : ℕ) (s : ((prism p).R E)) (v : Col ((prism p).R E) 1) :
    Drop.red p x L _ (integral p E 1 v) ∈ LinearMap.range
        (Drop.redMatrix p x L (flatten (integral p E 1) (integral p E 1)
          (s • (LinearMap.id : Col ((prism p).R E) 1 →ₗ[((prism p).R E)] Col ((prism p).R E) 1)))) ↔
      Ideal.Quotient.mk (pair ((p.val:((prism p).R E))^L) (cutoff p ((prism p).R E) x)) s ∣
        Ideal.Quotient.mk (pair ((p.val:((prism p).R E))^L) (cutoff p ((prism p).R E) x)) (v 0) := by
  let π := Ideal.Quotient.mk (pair ((p.val:((prism p).R E))^L) (cutoff p ((prism p).R E) x))
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨b,rfl⟩ := Drop.red_onto w
    obtain ⟨z,rfl⟩ := (integral p E 1).surjective b
    rw [← Drop.red_mulVec,flatten_apply,← beta_red,← beta_red] at hw
    have he := (beta x L (integral p E 1)).injective hw
    have h0 := congrFun he 0
    change π (s * z 0) = π (v 0) at h0
    exact ⟨π (z 0),h0.symm.trans (map_mul π _ _)⟩
  · rintro ⟨w,hw⟩
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective w
    let z : Col ((prism p).R E) 1 := fun _ => b
    refine ⟨Drop.red p x L _ (integral p E 1 z),?_⟩
    rw [← Drop.red_mulVec,flatten_apply,← beta_red,← beta_red]
    apply congrArg (beta x L (integral p E 1))
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change π (s * b) = π (v 0)
    exact (map_mul π _ _).trans hw.symm

variable [IsGalois ℚ E] (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → ((prism p).R E)) (x : Tilt p) (L : ℕ)

/-- Spectral 8041–8054. Each reading tests membership in the range of
the flattened generator power on the whole reduced integral coordinate space. -/
theorem encoded_rows (hx : x ≠ 0) (hL : enough τ q x L)
    (ψ : readingType (m:=m) τ q x L) (hψ : reads τ q P a x L ψ)
    (y : (Fin m × Over.Ix E) → L62.Trunc p x L) :
    y ∈ encode (LinearMap.ker ψ) ↔ ∀ i,
      Drop.redMatrix p x L (flatten (integral p E m) (integral p E 1) (singleRow P a i)) y ∈
        LinearMap.range (Drop.redMatrix p x L (flatten (integral p E 1) (integral p E 1)
          ((parameter τ i ^ q i) • (LinearMap.id : Col ((prism p).R E) 1 →ₗ[((prism p).R E)] Col ((prism p).R E) 1)))) := by
  obtain ⟨b,rfl⟩ := Drop.red_onto y
  obtain ⟨z,rfl⟩ := (integral p E m).surjective b
  rw [encode_mem]
  refine (row_kernel τ q P a x L hx hL ψ hψ (project p E x L m z)).trans ?_
  apply forall_congr'
  intro i
  rw [← Drop.red_mulVec,flatten_apply,scalar_dvd,map_pow]
  let π := Ideal.Quotient.mk (pair ((p.val:((prism p).R E))^L) (cutoff p ((prism p).R E) x))
  have h : π ((P:((prism p).R E)) * rowMap a z i) =
      (P:frameRing p ((prism p).R E) x L) * rowMap (fun l j => π (a l j)) (project p E x L m z) i :=
    drop_row (cutoff p ((prism p).R E) x) ((p.val:((prism p).R E))^L) P a z i
  exact (congrArg (fun t => π (parameter τ i) ^ q i ∣ t) h).symm.to_iff

end
end Erdos366.FrameCost
