import DegreeContactNorm
import GridCap

/-! Compute total contacts with the selected short flags via their
first rows. This avoids any dependence on a chosen basis completion. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {x y : E}

def detValue (x y : E) (r : ℤ × ℤ) := (r.1:E)*y - r.2*x

theorem total_det (hn : Nonrational x y) (f : Flag) :
    (∑' p, detAt f x y p) =
      projective x y - archMean x y + meanLog (detValue x y (f.i,f.j)) := by
  have h := (summable_heightAt hn).hasSum.sub (hasSum_finite_log (detValue x y (f.i,f.j)))
  have he : detAt f x y = (fun p : Nat.Primes => heightAt x y p -
      ∑ v : PPlace E p.val, v.place.weight * Real.log (v.val.abv (detValue x y (f.i,f.j)))) := by
    funext p
    simp only [detAt,detValue,heightAt,mul_sub,sum_sub_distrib]
  rw [he,h.tsum_eq,projective,meanLog]
  ring

private def rowOf (f : Flag) : ℤ × ℤ := (f.i,f.j)

private theorem row_spec (r : ↥shortLines) :
    rowOf (shortRepresentative r.val r.property) = r.val :=
  (shortLines_realized r.val r.property).choose_spec.1

private theorem row_repr {f : Flag} (h : f ∈ shortList) :
    ∃ r : ↥shortLines, f = shortRepresentative r.val r.property ∧ rowOf f = r.val := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp h
  exact ⟨r,rfl,row_spec _⟩

private theorem row_injective (n : ℤ) :
    Set.InjOn rowOf ↑(shortList.filter (fun f => f.form = n)) := by
  intro f hf g hg he
  obtain ⟨a,ha,ea⟩ := row_repr (mem_filter.mp hf).1
  obtain ⟨b,hb,eb⟩ := row_repr (mem_filter.mp hg).1
  have hab : a=b := Subtype.ext (ea.symm.trans (he.trans eb))
  subst b
  exact ha.trans hb.symm

private theorem row_image (n : ℤ) :
    (shortList.filter (fun f => f.form = n)).image rowOf =
      shortLines.filter (fun r => lineForm r = n) := by
  ext r
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    obtain ⟨q,_,he⟩ := row_repr (mem_filter.mp hf).1
    exact mem_filter.mpr ⟨he.symm ▸ q.property,(mem_filter.mp hf).2⟩
  · intro h
    obtain ⟨hr,he⟩ := mem_filter.mp h
    let q : ↥shortLines := ⟨r,hr⟩
    have hs := row_spec q
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨q,mem_attach ..,rfl⟩,?_⟩,hs⟩
    change lineForm (rowOf (shortRepresentative q.val q.property)) = n
    rw [hs]
    exact he

theorem detValue_ne (hn : Nonrational x y) {r : ℤ × ℤ} (hr : r ∈ shortLines) :
    detValue x y r ≠ 0 := by
  obtain ⟨f,rfl,_⟩ := shortLines_realized r hr
  exact det_ne f hn

theorem short_total (hn : Nonrational x y) (n : ℤ) :
    (∑ f ∈ shortList.filter (fun f => f.form = n), ∑' p, detAt f x y p) =
      ∑ r ∈ shortLines.filter (fun r => lineForm r = n),
        (projective x y - archMean x y + meanLog (detValue x y r)) := by
  rw [← row_image,sum_image (row_injective n)]
  exact sum_congr rfl fun f _ => total_det hn f

theorem short_triple (hn : Nonrational x y) {n : ℤ} {r s t : ℤ × ℤ}
    (h : shortLines.filter (fun r => lineForm r = n) = {r,s,t})
    (h1 : r ∉ ({s,t}:Finset (ℤ × ℤ))) (h2 : s ∉ ({t}:Finset (ℤ × ℤ))) :
    (∑ f ∈ shortList.filter (fun f => f.form = n), ∑' p, detAt f x y p) =
      3*(projective x y - archMean x y) +
        meanLog (detValue x y r * detValue x y s * detValue x y t) := by
  have ne (a : ℤ × ℤ) (ha : a ∈ ({r,s,t}:Finset (ℤ × ℤ))) : detValue x y a ≠ 0 :=
    detValue_ne hn (mem_filter.mp (h.symm ▸ ha)).1
  rw [short_total hn,h,sum_insert h1,sum_insert h2,sum_singleton,
    meanLog_mul (mul_ne_zero (ne r (by simp)) (ne s (by simp))) (ne t (by simp)),
    meanLog_mul (ne r (by simp)) (ne s (by simp))]
  ring

end
end Global366
#print axioms Global366.total_det
#print axioms Global366.short_total
#print axioms Global366.short_triple
