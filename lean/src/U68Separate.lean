import U68Ring

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S] {ι : F.A →+* S}
variable (A B : Place (F := F) ι)

open Global366 Global366.SymStep

theorem kernel_pass (hz : B.e A.ξ = 0) {x y : S} (he : A.e x = A.e y) :
    B.e x = B.e y := by
  obtain ⟨d,hd⟩ := (A.ker (x-y)).mp (by rw [map_sub,he,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub,hd,map_mul,hz,zero_mul]

theorem shift_eq (hz : B.e A.ξ = 0) : A.s = B.s := by
  obtain ⟨u,hu,_,he,hp,_⟩ := prime_lift F A.s
  have he' : A.e (ι u) = A.e (p.val:S) := by rw [A.incl,he,map_natCast]
  have hb := kernel_pass A B hz he'
  rw [B.incl,map_natCast,← he] at hb
  have ht := congrArg (ord p) hb
  rw [shift_order F _ hu,shift_order F _ hu] at ht
  have hq : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  exact (zpow_right_strictMono₀ hq).injective (mul_right_cancel₀ hp.ne' ht.symm)

open scoped TensorProduct
open Global366.Jet.L62 NumberField
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

def actual (s : ℤ) (g : Fontaine.Branch p K) :
    Place (F := prism p) (algebraMap (prism p).A ((prism p).R K)) :=
  ⟨s,slotEv (prism p) s g,slotXi (prism p) s g,slotEv_incl (prism p) s g,
    slotEv_norm (prism p) s g,slotEv_zero (prism p) s g,slotXi_regular (prism p) s g⟩

theorem distinct (hne : (s,g) ≠ (t,h)) :
    (actual t h).e (actual s g).ξ ≠ 0 := by
  intro hz
  have hs : s = t := shift_eq (actual s g) (actual t h) hz
  subst t
  apply hne
  congr 1
  apply Fontaine.branch_ext
  intro x
  let b := (1 : (prism p).A) ⊗ₜ[ℤ] (x : 𝓞 K)
  have hev (f : Fontaine.Branch p K) : (actual s f).e b = f x := by
    change slotEv (prism p) s f _ = _
    rw [slotEv_tmul,map_one,map_one,one_mul]
  obtain ⟨u,_,_,_,hu⟩ := cut_lift (actual s g) b
  have hb := kernel_pass (actual s g) (actual s h) hz hu
  rw [(actual s g).incl,hev] at hu
  rw [(actual s h).incl,hev] at hb
  exact hu.symm.trans hb

end
end Erdos366.Jets
