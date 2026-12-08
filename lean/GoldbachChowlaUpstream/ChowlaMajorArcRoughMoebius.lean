import Mathlib
import GoldbachChowlaUpstream.MoebiusShiftedPrimesLargeShift
import GoldbachChowlaUpstream.BinaryShiftShortMixedEnergy

/-!
L-goldbach-chowla-major-arc-rough-moebius.

Route: GRH from Main gives GoldbachQuasiRh.q7f (1/2).  The verified module
Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift (GoldbachQuasiRh.q9r, qag, qdp) bounds the
twisted Moebius sum uniformly in the modulus.  Its rough version qdp has a Rankin tail with a factor
Z^6, too weak at z = exp(L^(3/4)); below, qo1, qiz and qdp are copied from that module with two
changes: the harmonic bound on the reciprocal prime sum in qiz is replaced by Mertens second theorem
(ErdosStraus.PrimeEstimates.Mertens.mertensSecond from Conjectures.Goldbach.BinaryShiftShortMixedEnergy),
and the tail of qdp is kept abstract.  The rest is the filter bridge and the asymptotics in L = log H.
-/

namespace ChowlaMajorArcRM

/-- Half-plane non-vanishing of Dirichlet `L`-functions (Dirichlet GRH, matching
`DirichletLNonvanishingRightOfHalf` in `lsernau/grh-lean`). -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem cm_q7f (hGRH : DirichletGRH) : GoldbachQuasiRh.q7f (1/2:ℝ) := by
  intro Q _ χ z _ _ hz₁ hz
  by_contra hgt
  push Not at hgt
  exact hGRH Q χ z hgt (Or.inr fun h1 => by rw [h1] at hz₁; norm_num at hz₁) hz

theorem cm_mertens : ∃ B : ℝ, ∀ Z : ℕ, 8 ≤ Z →
    (∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime, (1/(p:ℝ))) ≤ Real.log (Real.log (Z:ℝ)) + B := by
  obtain ⟨C, hC, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant + C / Real.log 2, fun Z hZ => ?_⟩
  have hZr : (8:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hZ
  have h2 : (2:ℝ) ≤ (Z:ℝ) := by linarith
  have hM' := (abs_le.mp (hM (Z:ℝ) h2)).2
  rw [Nat.floor_natCast] at hM'
  have hlogZ : Real.log 2 ≤ Real.log (Z:ℝ) := Real.log_le_log (by norm_num) h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCdiv : C / Real.log (Z:ℝ) ≤ C / Real.log 2 := div_le_div_of_nonneg_left hC.le hlog2 hlogZ
  have hsub : (∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime, (1/(p:ℝ))) ≤
      ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum Z := by
    unfold ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      exact ⟨hp.2, hp.1.2⟩
    · intro _ _ _
      positivity
  linarith

end ChowlaMajorArcRM

section CMCopied
open AddChar renaming map_add_eq_mul->t3,sum_eq_zero_of_ne_one->o5
open ArithmeticFunction renaming moebius->wq,abs_moebius_le_one->yh,vonMangoldt_nonneg->yj,vonMangoldt_le_log->n4,moebius_eq_zero_of_not_squarefree->xs,vonMangoldt_eq_zero_iff->e6,moebius_mul_coe_zeta->ej,coe_mul_zeta_apply->et,vonMangoldt_sum->i4
open Classical renaming choose_spec->wp,choose->y8
open Complex renaming norm_real->ve,exp->wo,cpow_def_of_ne_zero->zs,norm_natCast_cpow_of_pos->yg,ofReal_natCast->yt,continuous_ofReal->g7,ofReal_one->gl,norm_natCast->bh,continuous_exp->bu,norm_cpow_eq_rpow_re_of_pos->c7,ofReal_ne_zero->cc,ofReal_pow->dr,ofReal_mul->dz,ofReal_zero->fm,ofReal_re->fv,exp_add->kb,norm_conj->kc,ofReal_log->kg,normSq_eq_norm_sq->kt,ofReal_sum->ml,mul_cpow_ofReal_nonneg->n5,cpow_add->nl,abs_re_le_norm->ns,abs_im_le_norm->nu,exp_int_mul_two_pi_mul_I->nv,ofReal_exp->pk,norm_exp_ofReal_mul_I->pt,norm_ofNat->t4,norm_intCast->tn,re_le_norm->uh
open Complex renaming ofReal_im->um,ofReal_div->xz,ofReal_neg->a5,re_sum->a6,norm_le_of_forall_mem_frontier_norm_le->ap,exp_conj->av,ofReal_inv->i5,ofReal_sub->i6,exp_zero->o1,norm_I->ok,ofReal_intCast->j9
open DirichletCharacter renaming changeLevel->qj,changeLevel_eq_cast_of_dvd->ft,card_eq_totient_of_hasEnoughRootsOfUnity->pc,sum_char_inv_mul_char_eq->e5,changeLevel_one->i7
open ENNReal renaming ofReal->y5,ofReal_natCast->r9,ofReal_mul->rh,ofReal_le_ofReal->ub,ofReal_ne_top->x5,ofReal_add->i8,sum_ne_top->i9,ofReal_sum_of_nonneg->o9
open Equiv renaming Perm->ws,swap->lr,swap_apply_of_ne_of_ne->nk,sum_comp->sl,prod_comp->ue
open Equiv.Perm renaming mem_support->lz,support_eq_empty_iff->x3
open Filter renaming atTop->u4,Tendsto->a7
open Filter.Eventually renaming of_forall->qn
open Filter.Tendsto renaming const_mul_atTop->sm
open Fin renaming last->v5,ext->y7,prod_univ_castSucc->kx,succ->mf,prod_univ_succ->ri,castSucc_ne_last->xf,prod_univ_succAbove->aw,cons_zero->ey
open Finset renaming mem_filter->q4,sum_congr->q6,Ioc->q8,Icc->q9,univ->qa,sum_le_sum->qc,mul_sum->qd,mem_univ->qe,mem_powersetCard->qh,range->qi,mem_Icc->qk,sum_comm->qo,mem_Ioc->qr,mem_insert_of_mem->qv,sum_nonneg->qw,sum_eq_zero->qx,sum_const->qz,mem_product->v9,sum_mul->vj,mem_image->vl,mem_insert_self->vo,prod_pos->vp,dvd_prod_of_mem->vr,mem_range->vv,prod_congr->vx,mem_biUnion->w6,sum_filter->wb,card_univ->wj,card_le_card->wk,disjoint_left->wr
open Finset renaming sum_le_sum_of_subset_of_nonneg->wu,mem_insert->wz,induction_on->z5,sum_add_distrib->zc,mem_sdiff->zg,prod_mul_distrib->zi,mem_singleton->zl,prod_insert->zm,filter_subset->zp,prod_const->zr,prod_nonneg->zt,abs_sum_le_sum_abs->zv,mem_coe->zx,card_le_card_of_injOn->zy,sum_product->y4,sum_sub_distrib->ym,sum_eq_single->yo,not_nonempty_iff_eq_empty->yu,sum_insert->yv,mem_of_mem_erase->yy,mem_union_right->g3,mem_singleton_self->g9,single_le_sum->gn,mem_erase->gq,mem_union_left->b7,sum_image->ba,sum_subset->bj,prod_inv_distrib->bk,mem_union->bp,card_union_le->br
open Finset renaming eq_empty_iff_forall_notMem->bs,sum_coe_sort->bv,sum_filter_add_sum_filter_not->bw,Ico->bz,prod_eq_zero->ca,card_filter->cd,mem_image_of_mem->ch,prod_le_prod'->co,sum_const_zero->cp,card_empty->cr,sum_bij->cu,card_bij->cz,mem_sigma->d8,sum_mul_sq_le_sq_mul_sq->d9,card_image_le->dh,mul_prod_erase->dw,prod_le_prod₀->f0,sum_empty->fc,card_product->fo,prod_filter_mul_prod_filter_not->fs,card_insert_of_notMem->fy,card_pos->fz,sum_biUnion->k3,card_biUnion_le->k6,card_range->ky,mem_Ico->kz,mem_sort->lm,sum_div->ls,nonempty_iff_ne_empty->m5,mem_inter->m8
open Finset renaming prod_const_one->mb,prod_singleton->mc,sum_card_fiberwise_eq_card_filter->md,prod_dvd_prod_of_dvd->mg,sum_fiberwise_of_maps_to->mj,add_sum_erase->mm,filter_eq_empty_iff->mo,prod_eq_one->mq,prod_empty->na,measurable_sum->ng,sum_range_succ->nh,card_powersetCard->ni,insert_subset->nm,sum_le_univ_sum_of_nonneg->nw,card_le_univ->p4,prod_bij->p7,prod_pow->p8,card_insert_le->pd,card_union_of_disjoint->pu,prod_div_distrib->py,card_eq_zero->r6,card_sdiff_of_subset->ra,sum_neg_distrib->rb,card_image_of_injOn->rj,sum_ite_eq'->rk,prod_coe_sort->rv,sum_sigma'->rx,card_biUnion->sh,mem_powerset->sj,card_image_of_injective->sn
open Finset renaming eq_of_subset_of_card_le->so,prod_ne_zero_iff->sp,card_eq_one->t5,card_erase_of_mem->uc,card_le_one->ui,ne_of_mem_erase->un,prod_union->uo,card_singleton->x6,sum_union->x7,product_subset_product->xg,erase_subset->xq,filter_subset_filter->xu,sum_range_eq_add_Ico->xv,prod_image->aj,sum_ite_eq->ak,sum_boole->ax,card_filter_le->ef,prod_eq_single->eg,card_filter_add_card_filter_not->el,prod_biUnion->ew,prod_filter->ia,sum_Ico_sub->ib,sum_mul_sum->ic,card_eq_sum_card_fiberwise->ik,card_sdiff_add_card_inter->il,range_mono->io,sum_eq_single_of_mem->oe,sum_le_sum_of_subset->og,filter_mem_eq_inter->ol,card_erase_add_one->ot
open Finset renaming inter_subset_left->ow,univ_eq_empty_iff->ox,sum_filter_of_ne->j7,sum_sdiff_eq_sub->j8,disjoint_filter->jc,sum_range_succ'->jd,image_eq_empty->jo,sum_range_sub'->jp
open Fintype renaming card_fin->wn,sum_prod_type->yq,mem_piFinset->bc,prod_sum->dl,card_prod->l3,card_coe->lu,card_piFinset->pe,sum_equiv->ry,card_finset->u9,card_perm->uq,sum_prod_type'->ur,card_fun->x8,prod_prod_type->e7,card_pi->eb,sum_prod_type_right->oh
open Function renaming mem_support->xh
open Int renaming cast_natCast->zd,ofNat_dvd->yz,natAbs_of_nonneg->g8,mul_ediv_cancel_left->d7,dvd_natAbs->f7,isCoprime_iff_nat_coprime->km,toNat_of_nonneg->kr,natCast_natAbs->lb,mul_ediv_cancel'->lw,lt_floor_add_one->mr,cast_abs->n6,cast_neg->po,cast_mul->rc,floor_le->t6,fract_nonneg->x9,card_Icc->xw,cast_sub->xx,natAbs_mul->a8,natAbs_pos->a9,gcd_dvd_right->al,cast_ne_zero->ay,gcd_dvd_left->az,emod_nonneg->ec,ofNat_dvd_left->ie,ediv_one->iq,isCoprime_iff_gcd_eq_one->oa,one_le_abs->om,cast_zero->oy,cast_add->je,cast_sum->jf
open Int renaming fract_add_intCast->jq
open List renaming pairwise_iff_getElem->ku,mem_cons_self->ld,mem_cons_of_mem->mu,mem_ofFn->nt,mem_toFinset->tj,getD_eq_getElem->tp,map_cons->xc,prod_cons->aa,mem_map->e8,mem_filter->ed,mem_range->en,mem_iff_get->o2,ofFn_eq_map->o3,toFinset_card_of_nodup->oi,mem_cons->oz
open MeasureTheory renaming integral_const_mul->wf,Integrable->wl,volume->z0,integral_congr_ae->zq,IntegrableOn->ga,setIntegral_congr_fun->gp,norm_integral_le_integral_norm->gx,setIntegral_mono_on->bm,integral_mul_const->ck,integral_add->f8,measure_mono->kh,integral_add_right_eq_self->me,integral_nonneg->p9,integral_mono_of_nonneg->rt,integral_Iic_eq_integral_Iio->t7,integral_add_compl->us,integral_Icc_eq_integral_Ioc->e9,integral_add_left_eq_self->ek,setIntegral_le_integral->eu,setIntegral_congr_set->ez,integrable_zero->o6,integral_sub->on,ae_eq_univ->j3
open Metric renaming ball_mem_nhds->nn,mem_closedBall->eh
open MulChar renaming map_nonunit->r7
open Nat renaming cast_nonneg->qf,Coprime->qy,mul_div_cancel'->vd,Prime->vm,prime_of_mem_primeFactors->w5,factorial->wa,cast_pos->wc,mem_divisors->ww,pos_of_ne_zero->z6,cast_mul->zj,floor_le->zu,prime_dvd_prime_iff_eq->zz,eq_of_mul_eq_mul_left->yc,mul_le_mul_left->ye,mul_pos->yf,succ_pos->yn,gcd_dvd_right->yp,mul_le_mul_right->yw,gcd_dvd_left->g5,le_of_dvd->g6,lt_floor_add_one->gb,pow_le_pow_right->gc,mem_primeFactors->gu,cast_one->b8,gcd->bl,dvd_gcd->bo,dvd_of_mem_primeFactors->bq,sub_add_cancel->c5,add_le_add_right->c8,ceil_lt_add_one->cb
open Nat renaming coprime_of_dvd->ce,one_le_iff_ne_zero->cf,coprime_iff_gcd_eq_one->ci,mod_eq_of_lt->cn,div_lt_iff_lt_mul->cq,cast_prod->d4,choose->da,coprime_mul_iff_right->db,gcd_pos_of_pos_left->df,cast_sub->di,factorial_pos->dj,div_add_mod->dp,cast_ne_zero->ds,div_le_div_right->du,div_pos->dy,cast_sum->f9,lt_of_lt_of_eq->fa,mul_div_cancel_left->fd,log->fg,succ_le_of_lt->fh,div_le_self->fp,div_mul_le_self->fq,add_sub_cancel_left->fw,div_dvd_of_dvd->k4,cast_zero->k7,cast_pow->kj,cast_le->kn,cast_ofNat->l4,cast_add->li,mul_add_mod->ln
open Nat renaming card_Icc->m3,le_mul_of_pos_left->m4,totient_pos->m6,coprime_primes->mv,mul_le_mul->mw,pow_pos->mx,div_eq_of_lt->no,dvd_mul_left->np,pow_le_pow_left->p5,mul_add_div->pa,factorial_ne_zero->pj,coprime_mul_iff_left->pp,lt_pow_succ_log_self->ps,pow_log_le_self->r8,add_mul_mod_self_right->rl,add_sub_cancel->rm,mul_div_le->rn,one_le_two_pow->ro,le_div_iff_mul_le->rq,pos_of_dvd_of_pos->rr,two_pow_pos->ru,gcd_pos_of_pos_right->sf,add_le_add->ss,strong_induction_on->su,dvd_one->sy,card_Ioc->t8,ne_of_gt->t9,squarefree_mul->tc,coprime_prod_right_iff->tq,mul_dvd_mul_left->tr
open Nat renaming primeFactors_mul->ts,coprime_prod_left_iff->u8,add_le_add_left->ua,prod_primeFactors_of_squarefree->ud,ceil_le->uk,div_div_eq_div_mul->ut,dvd_of_mod_eq_zero->uu,gcd_comm->uw,totient_eq_mul_prod_factors->x4,le_of_not_lt->xa,succ_ne_zero->xb,lt_succ_iff->xp,prod_primeFactors_dvd->ag,dvd_add_right->am,card_eq_fintype_card->aq,floor_pos->ar,ceil_eq_zero->e0,dvd_add_left->e3,le_mul_of_pos_right->e4,coprime_one_right->ei,coprime_one_left->eo,floor_mono->ep,one_mem_divisors->er,lt_mul_div_succ->ex,div_mul_cancel->ig,mul_div_cancel->ii,zero_lt_succ->o4,exists_eq_succ_of_ne_zero->o7,mul_sub->o8,gcd_le_left->ob
open Nat renaming le_self_pow->oc,coprime_div_gcd_div_gcd->oj,eq_of_mul_eq_mul_right->oo,le_of_mul_le_mul_left->ou,sub_lt_left_of_lt_add->ov,choose_eq_zero_of_lt->j4,mul_dvd_mul_iff_left->j5,add_sub_add_right->jr
open Nat.Coprime renaming prod_right->n7,prod_left->pg
open Prod renaming ext->yk,swap_prod_mk->tk,fst_mul->ir,snd_mul->it
open Rat renaming cast_prod->j6,cast_inv->jg
open Real renaming log->q3,exp->qb,rpow_le_rpow_of_exponent_le->qg,rpow_natCast->qq,pi->v4,norm_eq_abs->vb,rpow_nonneg->vg,rpow_add->vh,sqrt->vq,log_nonneg->w7,exp_le_exp->w9,log_le_log->we,rpow_pos_of_pos->wx,exp_pos->z1,rpow_le_rpow->z2,rpow_mul->z3,rpow_neg->z8,rpow_one->za,one_le_rpow->y9,exp_nat_mul->gd,rpow_le_one_of_one_le_of_nonpos->gf,rpow_def_of_pos->gv,log_pow->bf,exp_one_lt_d9->bn,rpow_lt_one_of_one_lt_of_neg->bt,exp_add->bx,sqrt_nonneg->c6,rpow_zero->cj,exp_log->cl,log_exp->cm
open Real renaming rpow_le_rpow_of_nonpos->cw,tendsto_log_atTop->cx,add_one_le_exp->dg,log_le_sub_one_of_pos->dm,log_mul->dv,log_pos->fb,continuous_fourierChar->fi,rpow_two->k8,one_sub_inv_le_log_of_pos->ka,rpow_neg_one->ke,sqrt_le_sqrt->kf,sum_le_exp_of_nonneg->kv,log_div->l5,sq_sqrt->l6,norm_of_nonneg->lj,log_lt_log->lq,log_le_rpow_div->lx,rpow_sub->m9,sin->nx,exp_nonneg->pb,exp_mul->rz,exp_neg->s7,sqrt_mul->sg,one_le_exp->tf,pi_ne_zero->tg,sqrt_sq->u5,norm_fourier_le_integral_norm->uj,sqrt_eq_rpow->ux,log_rpow->xd,pi_pos->xj
open Real renaming continuous_sin->xr,cos->ac,sqrt_mul_self->ad,summable_nat_pow_inv->ah,sqrt_pos->au,log_le_iff_le_exp->ea,log_two_lt_d9->ij,log_inv->iu,rpow_intCast->iv,exp_lt_exp->od,summable_nat_rpow_inv->oq,exp_sum->jh,le_log_iff_exp_le->jj
open Set renaming Icc->wg,Ico->go,Ioi->be,mem_Ioi->k5,InjOn->ko,mem_Icc->l7,mem_Iio->lh,disjoint_left->mh,mem_setOf_eq->nq,PairwiseDisjoint->pv,mem_inter_iff->pz,mem_iUnion₂->s8,mem_union->th,MapsTo->tt,sdiff_subset->u6,mem_iUnion->uy,mem_Ico->xk,uIcc->xl,mem_compl_iff->an,mem_univ->jk,union_sdiff_cancel->jl
open Subtype renaming ext->y3,ext_iff->ee
open ZMod renaming intCast_zmod_eq_zero_iff_dvd->ze,stdAddChar->zw,isUnit_iff_coprime->ya,natCast_zmod_val->yl,castHom->yr,val_natCast_of_lt->g4,natCast_self->gy,natCast_eq_zero_iff->nj,intCast_surjective->nr,natCast_eq_natCast_iff'->r5,inv_mul_of_unit->s9,card_units_eq_totient->tu,cast_natCast->iw
open intervalIntegral renaming integral_congr->bd,integral_eq_sub_of_hasDerivAt->dn,integral_add_adjacent_intervals->kw,norm_integral_le_of_norm_le_const->my,integral_const_mul->rf,norm_integral_le_integral_norm_uIoc->xy,integral_mul_deriv_eq_deriv_mul->ai

namespace ChowlaMajorArcRM
open Complex Filter Metric Set MeasureTheory ArithmeticFunction
open GoldbachQuasiRh
open scoped BigOperators Classical Interval Topology ArithmeticFunction.Moebius
noncomputable section
lemma cm_qo1 (P:Finset ℕ) (hP:∀ p∈P,vm p)
  (N:ℕ) {i:ℝ} (z:0< i) :
  (∑ a∈(q9 1 N).filter (fun a=>a.primeFactors⊆P),(a:ℝ)^(-i))<=∏ p∈P,(1-(p:ℝ)^(-i))⁻¹:=by
 induction P using z5 with
 | empty=>
  simp only[na]
  have hf:(q9 1 N).filter (fun a=>a.primeFactors⊆∅)⊆{1}:=by{
intro a o;rw[q4,qk] at o;rw[zl];have hm:a.primeFactors=∅:=Finset.subset_empty.mp o.2;by_contra ha1;obtain ⟨p,hp,hu⟩:=Nat.exists_prime_and_dvd ha1;have h5:p∈a.primeFactors:=gu.mpr ⟨hp,hu,by omega⟩
rw[hm] at h5;exact Finset.notMem_empty p h5}
  calc
   (∑ a∈(q9 1 N).filter (fun a=>a.primeFactors⊆∅),(a:ℝ)^(-i))
    <= ∑ a∈({1}:Finset ℕ),(a:ℝ)^(-i):=
     wu hf fun _ _ _=>by positivity
   _ = 1:=by simp[Real.one_rpow]
 | insert p S hpNot ih=>
  have l:vm p:=hP p (vo p S);have hS:∀ q∈S,vm q:=fun q hq=>hP q (qv hq);have hr:=ih hS;rw[zm hpNot];let A:=(q9 1 N).filter (fun a=>a.primeFactors⊆insert p S);let B:=(q9 1 N).filter (fun b=>b.primeFactors⊆S);let g:ℕ->ℕ × ℕ:=fun a=>(a.factorization p,a/p^(a.factorization p))
  have h0:∀ a∈A,g a∈(qi (N+1)) ×ˢ B:=by{
intro a o;rw[q4,qk] at o;rw[v9,vv,q4,qk];have h4:p^(a.factorization p) ∣ a:=Nat.ordProj_dvd a p;have hn:p^(a.factorization p)<=a:=g6 o.1.1 h4;have hz:a.factorization p<2^(a.factorization p):=Nat.lt_two_pow_self;have j0:2^(a.factorization p)<=p^(a.factorization p):=p5 l.two_le _;have h7:1<=a/p^(a.factorization p):=dy hn (n8 l.pos _);have hj:a/p^(a.factorization p)<=N:=(fp a _).trans o.1.2;have v:¬ p ∣ (a/p^(a.factorization p)):=Nat.not_dvd_ordCompl l (by omega)
have hl:(a/p^(a.factorization p)).primeFactors⊆S:=by{
intro q hq;have hd:q ∣ a:=(bq hq).trans (k4 h4)
have he:q∈a.primeFactors:=
 gu.mpr ⟨w5 hq,hd,by omega⟩
rcases wz.mp (o.2 he) with rfl | hqS
. exact False.elim (v (bq hq))
. exact hqS}
exact ⟨by dsimp[g];omega,⟨h7,hj⟩,hl⟩}
  have h8:ko g A:=by
   intro a o b hb hi;have h1:a.factorization p=b.factorization p:=qt Prod.fst hi;have h2:a/p^(a.factorization p)=b/p^(b.factorization p):=qt Prod.snd hi;rw[<-vd (Nat.ordProj_dvd a p),<-vd (Nat.ordProj_dvd b p),h2,h1]
  have h9:∀ a∈A,(a:ℝ)^(-i)=((p:ℝ)^(-i))^(g a).1*((g a).2:ℝ)^(-i):=by{
intro a o;have hg:a=p^(g a).1*(g a).2:=(vd (Nat.ordProj_dvd a p)).symm
conv_lhs=>rw[hg]
rw[zj,Real.mul_rpow (by positivity) (by positivity),kj,
 ← qq,<-z3 (qf p),wy ((g a).1:ℝ),
 z3 (qf p),qq]}
  have h6:(∑ k∈qi (N+1),((p:ℝ)^(-i))^k)<=(1-(p:ℝ)^(-i))⁻¹:=by
   have ht:(1:ℝ)<(p:ℝ):=(by exact_mod_cast l.one_lt);let r:ℝ:=(p:ℝ)^(-i);have hv:0<=r:=(by dsimp[r];positivity);have h3:r<1:=bt ht (rg.mpr z);rw[geom_sum_eq h3.ne];have ho:(r^(N+1)-1)/(r-1)=(1-r^(N+1))/(1-r):=(by field_simp [sd.mpr h3.ne',sd.mpr h3.ne];ring);rw[ho,<-de];exact qm (by linarith [gj hv (N+1)]) (ao.mpr h3).le
  let F:ℕ × ℕ->ℝ:=fun x=>((p:ℝ)^(-i))^x.1*(x.2:ℝ)^(-i)
  calc
   (∑ a∈A,(a:ℝ)^(-i))
    = ∑ a∈A,F (g a):=q6 rfl h9
   _ = ∑ x∈A.image g,F x:=(ba (f:=F) (fun a o b hb h=>h8 o hb h)).symm
   _ <=∑ x∈(qi (N+1)) ×ˢ B,F x:=wu
      (fun x hx=>by obtain ⟨a,o,rfl⟩:=vl.mp hx;exact h0 a o)
      (fun _ _ _=>by dsimp[F];positivity)
   _ = (∑ k∈qi (N+1),((p:ℝ)^(-i))^k)*(∑ b∈B,(b:ℝ)^(-i)):=by{
rw[y4,vj];refine q6 rfl fun k _=>?_;simpa only [F] using (qd B (fun b=>(b:ℝ)^(-i)) (((p:ℝ)^(-i))^k)).symm}
   _ <=(1-(p:ℝ)^(-i))⁻¹*∏ q∈S,(1-(q:ℝ)^(-i))⁻¹:=
     ql h6 hr (qw fun _ _=>by positivity)
      (fl.mpr (pn.mpr (bt
       (by exact_mod_cast l.one_lt) (rg.mpr z)).le))
lemma cm_qiz {Z T N:ℕ} (hZ:8<=Z) (hT:1<=T) (S:ℝ) (hS:(∑ p∈(q9 1 Z).filter vm,(1/(p:ℝ)))<=S) :(∑ a∈(q8 T N).filter (q3i Z),(1/(a:ℝ)))<=64*qb (6*S)*(T:ℝ)^(-(1/q3 (Z:ℝ))):=by{
have hr:(0:ℝ)<(Z:ℝ):=by exact_mod_cast (by omega:0< Z)
have ja:(8:ℝ)<=(Z:ℝ):=by exact_mod_cast hZ
have j1:2< q3 (Z:ℝ):=by{
have kd:qb 1<2.72:=by linarith [bn]
have jb:qb 2<8:=by
 rw[show (2:ℝ)=1+1 by norm_num,bx]
 nlinarith [z1 1]
have h1:2< q3 8:=by
 rw[<-cm 2];exact lq (z1 2) jb
exact h1.trans_le (we (by norm_num) ja)}
have v:0< q3 (Z:ℝ):=by linarith
let l:ℝ:=1/q3 (Z:ℝ);let i:ℝ:=1-l;have hd:0< l:=px.mpr v;have hn:l<1/2:=(ma v).mpr (by linarith)
have ht:1/2< i:=by dsimp[i];linarith
have h0:0< i:=by linarith
have h4:(0:ℝ)<(T:ℝ):=by exact_mod_cast hT
have hb :(∑ a∈(q8 T N).filter (q3i Z),(1/(a:ℝ)))<=(T:ℝ)^(-l)*∑ a∈(q9 1 N).filter (q3i Z),(a:ℝ)^(-i):=by{
rw[qd]
have h5:(q8 T N).filter (q3i Z)⊆(q9 1 N).filter (q3i Z):=by
 intro a ha;rw[q4,qr] at ha;rw[q4,qk];exact ⟨⟨by omega,ha.1.2⟩,ha.2⟩
refine (qc fun a ha=>?_).trans
 (wu h5 fun a _ _=>by positivity)
have hm:(T:ℝ)<(a:ℝ):=by exact_mod_cast (qr.mp (q4.mp ha).1).1
have h8:(0:ℝ)<(a:ℝ):=h4.trans hm;have h1:(1:ℝ)<=((a:ℝ)/(T:ℝ))^l:=y9 ((lg h4).mpr hm.le) hd.le
calc
 1/(a:ℝ)=1*(a:ℝ)^(-1:ℝ):=by rw[zf,ke,de]
 _ <=((a:ℝ)/(T:ℝ))^l*(a:ℝ)^(-1:ℝ):=q7 h1 (vg h8.le _)
 _ = (T:ℝ)^(-l)*(a:ℝ)^(-i):=by
   rw[Real.div_rpow h8.le h4.le,z7,<-z8 h4.le];rw[wy ((a:ℝ)^l),w8,<-vh h8];congr 2;dsimp[i];ring}
let P:Finset ℕ:=(q9 1 Z).filter vm
have h7 :(∑ a∈(q9 1 N).filter (q3i Z),(a:ℝ)^(-i))<=∏ p∈P,(1-(p:ℝ)^(-i))⁻¹:=by{
have hi:(q9 1 N).filter (q3i Z)=(q9 1 N).filter (fun a=>a.primeFactors⊆P):=by
 ext a;simp only[q4,qk,q3i,P];constructor
 . rintro ⟨⟨ha1,haN⟩,_,hsm⟩;refine ⟨⟨ha1,haN⟩,fun p hp=>?_⟩;have o:=w5 hp;exact q4.mpr ⟨qk.mpr ⟨o.one_lt.le,hsm p hp⟩,o⟩
 . rintro ⟨⟨ha1,haN⟩,hsub⟩;refine ⟨⟨ha1,haN⟩,by omega,fun p hp=>(qk.mp (q4.mp (hsub hp)).1).2⟩
rw[hi];exact cm_qo1 P (fun p hp=>(q4.mp hp).2) N h0}
let Psmall:=P.filter (fun p:ℕ=>p<=6);let Plarge:=P.filter (fun p:ℕ=>¬ (p<=6));have h9:(∏ p∈P,(1-(p:ℝ)^(-i))⁻¹)=(∏ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹)*(∏ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹):=(fs P (fun p:ℕ=>p<=6) _).symm
have hg:(2:ℝ)^(-(1/2:ℝ))<=3/4:=by
 have jt:((2:ℝ)^(-(1/2:ℝ)))^2<=(3/4:ℝ)^2:=by
  rw[<-qq,<-z3 (by norm_num)]
  norm_num [ke]
 exact (sq_le_sq₀ (by positivity) (by norm_num)).mp jt
have h3:(∏ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹)<=64:=by{
have h5:Psmall⊆({2,3,5}:Finset ℕ):=by{
intro p hp;have hu:=(q4.mp hp).1;have u1:=(q4.mp hp).2;have o:=(q4.mp hu).2;have hy:=o.two_le;simp only[wz,zl]
interval_cases p
. left;rfl
. right;left;rfl
. exfalso;exact (by decide:¬ vm 4) o
. right;right;rfl
. exfalso;exact (by decide:¬ vm 6) o}
have ho:Psmall.card<=3:=(wk h5).trans (by decide)
have h6:∀ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹<=4:=by{
intro p hp;have o:=(q4.mp (q4.mp hp).1).2;have hy:(2:ℝ)<=(p:ℝ):=(by exact_mod_cast o.two_le)
have hz:(p:ℝ)^(-i)<=3/4:=by{
calc
 (p:ℝ)^(-i)<=(p:ℝ)^(-(1/2:ℝ)):=
  qg (by linarith) (by linarith)
 _ <=(2:ℝ)^(-(1/2:ℝ)):=by
  rw[z8 (by positivity),z8 (by norm_num)]
  exact inv_anti₀ (by positivity) (z2 (by norm_num) hy (by norm_num))
 _ <=3/4:=hg}
rw[l9 (by linarith) (by norm_num)]
linarith}
calc
 (∏ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹)<=∏ _p∈Psmall,(4:ℝ):=by
  refine f0 (fun p hp=>?_) h6;have he:(1:ℝ)<(p:ℝ):=(by exact_mod_cast (q4.mp (q4.mp hp).1).2.one_lt);exact fl.mpr (pn.mpr (bt he (rg.mpr h0)).le)
 _ = (4:ℝ)^Psmall.card:=zr (4:ℝ)
 _ <=(4:ℝ)^(3:ℕ):=gg (by norm_num) ho
 _ = 64:=by norm_num}
have h2:(∏ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹)<=qb (6*S):=by{
have h6:∀ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹<=qb (6/(p:ℝ)):=by{
intro p hp;have hu:=(q4.mp hp).1;have ji:6< p:=n9.mp (q4.mp hp).2;have u2:(7:ℝ)<=(p:ℝ):=by exact_mod_cast (by omega:7<=p)
have js:(p:ℝ)<=(Z:ℝ):=(by exact_mod_cast (qk.mp (q4.mp hu).1).2);have z:(0:ℝ)<(p:ℝ):=(by linarith)
have hf:(p:ℝ)^l<=3:=by
 rw[gv z]
 have h1:q3 (p:ℝ)*l<=1:=by
  dsimp[l];rw[pw,gm v];exact we z js
 exact (w9.mpr h1).trans (by linarith [bn])
have hz:(p:ℝ)^(-i)<=3/(p:ℝ):=by
 have hl:(p:ℝ)^(-i)=(p:ℝ)^l/(p:ℝ):=by
  dsimp[i];rw[show -(1-l)=l-1 by ring,m9 z,za]
 rw[hl];exact qm hf z.le
have j0:(p:ℝ)^(-i)<=1/2:=hz.trans (by
 rw[gs z (by norm_num)];linarith)
have hj:(1-(p:ℝ)^(-i))⁻¹<=1+2*(p:ℝ)^(-i):=by
 rw[<-de,vy (by linarith)]
 nlinarith [vg z.le (-i)]
have k0:2*(p:ℝ)^(-i)<=6/(p:ℝ):=by
 calc
  2*(p:ℝ)^(-i)<=2*(3/(p:ℝ)):=by linarith
  _ = 6/(p:ℝ):=by ring
calc
 (1-(p:ℝ)^(-i))⁻¹<=1+2*(p:ℝ)^(-i):=hj
 _ <=1+6/(p:ℝ):=by linarith
 _ <=qb (6/(p:ℝ)):=by linarith [dg (6/(p:ℝ))]}
have hq:(∑ p∈Plarge,(6/(p:ℝ)))<=6*S:=by{
have h5:Plarge⊆(q9 1 Z).filter vm:=zp _ _
calc
 (∑ p∈Plarge,(6/(p:ℝ)))=6*∑ p∈Plarge,(1/(p:ℝ)):=by rw[qd];exact q6 rfl fun p _=>by ring
 _ <=6*∑ p∈(q9 1 Z).filter vm,(1/(p:ℝ)):=q5
   (wu h5 fun _ _ _=>by positivity) (by norm_num)
 _ <=6*S:=q5 hS (by norm_num)}
calc
 (∏ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹)<=∏ p∈Plarge,qb (6/(p:ℝ)):=by
  refine f0 (fun p hp=>?_) h6;have he:(1:ℝ)<(p:ℝ):=(by exact_mod_cast (q4.mp (q4.mp hp).1).2.one_lt);exact fl.mpr (pn.mpr (bt he (rg.mpr h0)).le)
 _ = qb (∑ p∈Plarge,(6/(p:ℝ))):=(jh Plarge _).symm
 _ <=qb (6*S):=w9.mpr hq}
calc
 (∑ a∈(q8 T N).filter (q3i Z),(1/(a:ℝ)))
  <= (T:ℝ)^(-l)*(∏ p∈P,(1-(p:ℝ)^(-i))⁻¹):=
   hb.trans (q5 h7 (by positivity))
 _ = (T:ℝ)^(-l)*((∏ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹)*
    (∏ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹)):=by rw[h9]
 _ <=(T:ℝ)^(-l)*(64*(qb (6*S))):=q5
    (ql h3 h2 (zt fun p hp=>by
      have he:(1:ℝ)<(p:ℝ):=by exact_mod_cast (q4.mp (q4.mp hp).1).2.one_lt
      exact fl.mpr (pn.mpr (bt he (rg.mpr h0)).le))
     (by norm_num)) (by positivity)
 _ = 64*qb (6*S)*(T:ℝ)^(-(1/q3 (Z:ℝ))):=by dsimp[l];ring}
lemma cm_qdp {Θ eps:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  (hr:q7f Θ) (hv:0< eps) :
  ∃ C:ℝ,1<=C/\∀ (q H X Z T:ℕ) [NeZero q] [NeZero H],1<=X->1<=T->T<=X->∀ (χ:DirichletCharacter ℂ q) (t0:ℝ) (R:ℝ),(∑ a∈(q8 T X).filter (q3i Z),(1/(a:ℝ)))<=R->‖∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*q25 Z n*(n:ℂ)^((t0:ℂ)*I)‖<=C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(T:ℝ)*(X:ℝ)^(q0a Θ+eps)+(X:ℝ)*R:=by
 obtain ⟨C,hC,ho⟩:=q9r hΘlo hΘhi hr hv;refine ⟨C,hC,?_⟩;intro q H X Z T _ _ hX hT hTX χ t0 R hR;let f (n:ℕ):ℂ:=χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*(n:ℂ)^((t0:ℂ)*I)
 have hfMul (a m:ℕ) (ha:a≠0) (hm:m≠0):f (a*m)=f a*f m:=by{
dsimp[f];have hg:χ ((a*m:ℕ):ZMod q)=χ (a:ZMod q)*χ (m:ZMod q):=by rw[zj,dd]
have hu:(if (a*m).Coprime H then (1:ℂ) else 0)=(if a.Coprime H then (1:ℂ) else 0)*(if m.Coprime H then (1:ℂ) else 0):=by
  split_ifs <;> simp_all [pp]
have hy:((a*m:ℕ):ℂ)^((t0:ℂ)*I)=(a:ℂ)^((t0:ℂ)*I)*(m:ℂ)^((t0:ℂ)*I):=by rw[zj,<-yt,<-yt,n5 (qf a) (qf m),yt,yt]
rw[hg,hu,hy];ring}
 have hfNorm (n:ℕ) (hn:n≠0):‖f n‖<=1:=by{
dsimp[f];rw[vn,vn];have v:‖χ (n:ZMod q)‖<=1:=χ.norm_le_one _;have z:‖(if n.Coprime H then (1:ℂ) else 0)‖<=1:=by split_ifs <;> simp
have h3:‖(n:ℂ)^((t0:ℂ)*I)‖=1:=by
  rw[yg (z6 hn)];simp[cj]
rw[h3,wh];exact (ql v z (v7 _) wm).trans_eq (wh 1)}
 have he :(∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*q25 Z n*(n:ℂ)^((t0:ℂ)*I))=∑ a∈(q9 1 X).filter (q3i Z),f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ):=by{
have v :(∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*q25 Z n*(n:ℂ)^((t0:ℂ)*I))=∑ n∈q9 1 X,∑ a∈n.divisors.filter (q3i Z),f n*((μ (n/a):ℤ):ℂ):=by{
refine q6 rfl fun n _=>?_;have hz:=qag Z n
calc
  χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*q25 Z n*(n:ℂ)^((t0:ℂ)*I)
   = f n*(((μ n:ℤ):ℂ)*q25 Z n):=by dsimp[f];ring
  _ = f n*∑ a∈n.divisors.filter (q3i Z),((μ (n/a):ℤ):ℂ):=by rw[hz]
  _ = ∑ a∈n.divisors.filter (q3i Z),f n*((μ (n/a):ℤ):ℂ):=qd _ _ _}
rw[v]
have h5 :(∑ n∈q9 1 X,∑ a∈n.divisors.filter (q3i Z),f n*((μ (n/a):ℤ):ℂ))=∑ a∈(q9 1 X).filter (q3i Z),∑ m∈q9 1 (X/a),f (a*m)*((μ m:ℤ):ℂ):=by{
rw[rx,rx]
refine cu
  (fun p _=>(⟨p.2,p.1/p.2⟩:Σ _ : ℕ,ℕ)) ?_ ?_ ?_ ?_
. intro ⟨n,a⟩ hp
  rw[d8,qk,q4,ww] at hp;dsimp only at hp;rw[d8,q4,qk,qk];dsimp only;have i:0< a:=z6 hp.2.2.1;have ht:a<=n:=g6 (by omega) hp.2.1.1
  refine ⟨⟨⟨i,ht.trans hp.1.2⟩,hp.2.2⟩,⟨dy ht i,du hp.1.2⟩⟩
. intro ⟨n1,a1⟩ v ⟨n2,a2⟩ z heq;rw[d8,q4,ww] at v z;dsimp only at v z heq;have h9:a1=a2:=qt Sigma.fst heq
  have hl:n1/a1=n2/a2:=by
   have:=qt Sigma.snd heq;simpa using this
  have hj:n1=n2:=(by rw[<-vd v.2.1.1,<-vd z.2.1.1,hl,h9]);exact Sigma.ext hj (heq_of_eq h9)
. intro ⟨a,m⟩ hq;rw[d8,q4,qk,qk] at hq;dsimp only at hq
  have ja:a*m<=X:=by
   rw[wy];exact (rq hq.1.1.1).mp hq.2.2
  have h8:1<=a*m:=yf hq.1.1.1 hq.2.1;refine ⟨⟨a*m,a⟩,?_,?_⟩
  . rw[d8,qk,q4,ww];dsimp only;exact ⟨⟨h8,ja⟩,⟨v6 a m,by omega⟩,hq.1.2⟩
  . exact Sigma.ext rfl (heq_of_eq (fd m hq.1.1.1))
. intro ⟨n,a⟩ hp;rw[d8,q4,ww] at hp;dsimp only at hp ⊢;rw[vd hp.2.1.1]}
rw[h5];refine q6 rfl fun a ha=>?_;rw[qd];refine q6 rfl fun m hm=>?_;have j0:a≠0:=(q4.mp ha).2.1;have hi:m≠0:=by have:=(qk.mp hm).1;omega
rw[hfMul a m j0 hi,w8]}
 rw[he]
 have hd:Disjoint ((q9 1 T).filter (q3i Z)) ((q8 T X).filter (q3i Z)):=by
  rw[wr];intro a v z;have hw:=(qk.mp (q4.mp v).1).2;have k0:=(qr.mp (q4.mp z).1).1;omega
 have h6:(q9 1 X).filter (q3i Z)=(q9 1 T).filter (q3i Z)∪(q8 T X).filter (q3i Z):=by{
ext a;simp only[bp,q4,qk,qr];constructor
. rintro ⟨⟨v,z⟩,hs⟩
  by_cases hw:a<=T
  . left;exact ⟨⟨v,hw⟩,hs⟩
  . right;exact ⟨⟨by omega,z⟩,hs⟩
. rintro (⟨⟨v,z⟩,hs⟩ | ⟨⟨v,z⟩,hs⟩)
  . exact ⟨⟨v,z.trans hTX⟩,hs⟩
  . exact ⟨⟨by omega,z⟩,hs⟩}
 rw[h6,x7 hd];refine (k9 _ _).trans (zb ?_ ?_)
 ·
  calc
    ‖∑ a∈(q9 1 T).filter (q3i Z),f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖
      <= ∑ a∈(q9 1 T).filter (q3i Z),‖f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖:=zh _ _
    _ <=∑ _a∈(q9 1 T).filter (q3i Z),C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=by{
refine qc fun a ha=>?_;have j1:1<=a:=(qk.mp (q4.mp ha).1).1;have j2:a<=T:=(qk.mp (q4.mp ha).1).2;have h7:1<=X/a:=dy (j2.trans hTX) j1;have hf:((X/a:ℕ):ℝ)<=(X:ℝ):=(by exact_mod_cast fp X a)
have h0:(∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ))=∑ m∈q9 1 (X/a),χ (m:ZMod q)*(if m.Coprime H then (1:ℂ) else 0)*((μ m:ℤ):ℂ)*(m:ℂ)^((t0:ℂ)*I):=by
 refine q6 rfl fun m _=>by dsimp[f];ring
rw[vn,h0]
calc
 ‖f a‖*‖∑ m∈q9 1 (X/a),χ (m:ZMod q)*(if m.Coprime H then (1:ℂ) else 0)*((μ m:ℤ):ℂ)*(m:ℂ)^((t0:ℂ)*I)‖
  <= 1*(C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*((X/a:ℕ):ℝ)^(q0a Θ+eps)):=
   ql (hfNorm a (by omega)) (ho q H (X/a) h7 χ t0) (v7 _) wm
 _ <=C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=by{
rw[zf];refine q5 ?_ (by positivity)
exact z2 (qf _) hf
 (by linarith [(q58 hΘlo hΘhi).1])}}
    _ = (((q9 1 T).filter (q3i Z)).card:ℝ)*(C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps)):=by simp only[qz,w4]
    _ <=(T:ℝ)*(C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps)):=by{
have hb:((q9 1 T).filter (q3i Z)).card<=T:=
 (ef _ _).trans (by simp[m3])
exact q7 (by exact_mod_cast hb) (by positivity)}
    _ = C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(T:ℝ)*(X:ℝ)^(q0a Θ+eps):=by ring
 ·
  have o :‖∑ a∈(q8 T X).filter (q3i Z),f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖<=(X:ℝ)*∑ a∈(q8 T X).filter (q3i Z),(1/(a:ℝ)):=by{
rw[qd];refine (zh _ _).trans (qc fun a ha=>?_);have ji:T< a:=(qr.mp (q4.mp ha).1).1;have i:(0:ℝ)<(a:ℝ):=by exact_mod_cast (by omega:0< a)
have l:‖∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖<=((X/a:ℕ):ℝ):=by{
calc
 ‖∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖
  <= ∑ m∈q9 1 (X/a),‖f m*((μ m:ℤ):ℂ)‖:=zh _ _
 _ <=∑ _m∈q9 1 (X/a),(1:ℝ):=by
   refine qc fun m hm=>?_;have hi:m≠0:=(by have:=(qk.mp hm).1;omega);rw[vn];have jb:‖((μ m:ℤ):ℂ)‖<=1:=(by rw[tn];exact_mod_cast (yh (n:=m)));exact (ql (hfNorm m hi) jb (v7 _) wm).trans_eq (wh 1)
 _ = ((X/a:ℕ):ℝ):=by simp[m3]}
have h4:((X/a:ℕ):ℝ)<=(X:ℝ)*(1/(a:ℝ)):=by
  rw[pw,wd i];exact_mod_cast fq X a
rw[vn]
exact (dx (v7 _) (hfNorm a (by omega))).trans
  (l.trans h4)}
  calc
    ‖∑ a∈(q8 T X).filter (q3i Z),f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖
      <= (X:ℝ)*∑ a∈(q8 T X).filter (q3i Z),(1/(a:ℝ)):=o
    _ <=(X:ℝ)*R:=q5 hR (qf X)
end
end ChowlaMajorArcRM
end CMCopied

namespace ChowlaMajorArcRM

theorem cm_rankin : ∃ K : ℝ, 0 < K ∧ ∀ Z T N : ℕ, 8 ≤ Z → 1 ≤ T →
    (∑ a ∈ (Finset.Ioc T N).filter (GoldbachQuasiRh.q3i Z), (1/(a:ℝ))) ≤
      K * (Real.log (Z:ℝ)) ^ 6 * (T:ℝ) ^ (-(1/Real.log (Z:ℝ))) := by
  obtain ⟨B, hB⟩ := cm_mertens
  refine ⟨64 * Real.exp (6 * B), by positivity, fun Z T N hZ hT => ?_⟩
  have h := cm_qiz (N := N) hZ hT (Real.log (Real.log (Z:ℝ)) + B) (hB Z hZ)
  have hZr : (8:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hZ
  have hlogpos : 0 < Real.log (Z:ℝ) := Real.log_pos (by linarith)
  have hexp : Real.exp (6 * (Real.log (Real.log (Z:ℝ)) + B)) =
      Real.exp (6 * B) * (Real.log (Z:ℝ)) ^ 6 := by
    rw [show 6 * (Real.log (Real.log (Z:ℝ)) + B) =
        ((6:ℕ):ℝ) * Real.log (Real.log (Z:ℝ)) + 6 * B by push_cast; ring]
    rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hlogpos 6)]
    ring
  rw [hexp] at h
  calc _ ≤ _ := h
    _ = _ := by ring

section
theorem cm_bridge_a_key (z : ℝ) (hz : 0 ≤ z) (m : ℕ) (hm : 1 ≤ m) :
    (m = 1 ∨ z < (m.minFac : ℝ)) ↔ (∀ p ∈ m.primeFactors, ⌊z⌋₊ < p) := by
  constructor
  · rintro (h | h) p hp
    · subst h
      simp at hp
    · have hp' := Nat.mem_primeFactors.mp hp
      have h1 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
      have h2 : ⌊z⌋₊ < m.minFac := (Nat.floor_lt hz).mpr h
      omega
  · intro h
    by_cases h1 : m = 1
    · exact Or.inl h1
    · right
      have hpr : m.minFac.Prime := Nat.minFac_prime h1
      have hmem : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, Nat.minFac_dvd m, by omega⟩
      exact (Nat.floor_lt hz).mp (h _ hmem)

theorem cm_bridge (H Q U : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (τ z : ℝ) (hz : 0 ≤ z)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ m, P m ↔ ((m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)) :
    (∑ m ∈ (Finset.Icc 1 U).filter P,
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * χ (m : ZMod Q) * ((m : ℂ) ^ (Complex.I * (τ : ℂ)))) =
      ∑ n ∈ Finset.Icc 1 U, χ (n : ZMod Q) * (if n.Coprime H then (1:ℂ) else 0) *
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * GoldbachQuasiRh.q25 ⌊z⌋₊ n *
          (n : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have key := cm_bridge_a_key z hz m hm1
  rw [mul_comm Complex.I (τ : ℂ)]
  unfold GoldbachQuasiRh.q25
  by_cases hc : m.Coprime H
  · by_cases hr : ∀ p ∈ m.primeFactors, ⌊z⌋₊ < p
    · rw [ite_eq_left ((hP m).mpr ⟨key.mpr hr, hc⟩), ite_eq_left hc, ite_eq_left hr]
      ring
    · rw [ite_eq_right (fun h => hr (key.mp ((hP m).mp h).1)), ite_eq_left hc, ite_eq_right hr]
      ring
  · rw [ite_eq_right (fun h => hc ((hP m).mp h).2), ite_eq_right hc]
    ring
end

section
theorem cm_eventually (A A₀ C₀ K : ℝ) (hA : 0 < A) (hA₀ : 0 < A₀) (hC₀ : 0 < C₀) (hK : 0 < K) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      8 ≤ Real.exp (L ^ ((3:ℝ)/4)) ∧
      C₀ * (L ^ A₀ * (2 + 2 * L ^ (A + 25))) ^ ((1:ℝ)/10000) * Real.exp (-(737/1000000) * L) ≤
        1 / (2 * L ^ A) ∧
      K * L ^ ((9:ℝ)/2) * (2 * Real.exp (-(1/3200) * L ^ ((1:ℝ)/4))) ≤ 1 / (2 * L ^ A) := by
  have h1 : ∀ᶠ L in Filter.atTop, (7:ℝ) ≤ L ^ ((3:ℝ)/4) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).eventually_ge_atTop 7
  have h2 : ∀ᶠ L in Filter.atTop,
      L ^ (A₀ + (A + 25) + A) * Real.exp (-(737/1000000) * L) ≤ 1 / (8 * C₀) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A₀ + (A + 25) + A) (737/1000000)
      (by norm_num)).eventually (ge_mem_nhds (by positivity))
  have h3 : ∀ᶠ L in Filter.atTop,
      (L ^ ((1:ℝ)/4)) ^ (4 * ((9:ℝ)/2 + A)) * Real.exp (-(1/3200) * L ^ ((1:ℝ)/4)) ≤
        1 / (4 * K) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 * ((9:ℝ)/2 + A)) (1/3200)
      (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4))).eventually
      (ge_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((h1.and h2).and (h3.and (Filter.eventually_ge_atTop (1:ℝ))))
  refine ⟨max N 1, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hN L (le_trans (le_max_left _ _) hL)
  have hL0 : 0 < L := by linarith
  have hd : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  refine ⟨?_, ?_, ?_⟩
  · have := Real.add_one_le_exp (L ^ ((3:ℝ)/4))
    linarith
  · have ha1 : 1 ≤ L ^ A₀ := Real.one_le_rpow e4 hA₀.le
    have hb1 : 1 ≤ L ^ (A + 25) := Real.one_le_rpow e4 (by linarith)
    have hB1 : 1 ≤ L ^ A₀ * (2 + 2 * L ^ (A + 25)) := by nlinarith
    have hBpow : (L ^ A₀ * (2 + 2 * L ^ (A + 25))) ^ ((1:ℝ)/10000) ≤
        L ^ A₀ * (2 + 2 * L ^ (A + 25)) := by
      calc (L ^ A₀ * (2 + 2 * L ^ (A + 25))) ^ ((1:ℝ)/10000)
          ≤ (L ^ A₀ * (2 + 2 * L ^ (A + 25))) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        _ = L ^ A₀ * (2 + 2 * L ^ (A + 25)) := Real.rpow_one _
    have hBle : L ^ A₀ * (2 + 2 * L ^ (A + 25)) ≤ 4 * (L ^ A₀ * L ^ (A + 25)) := by nlinarith
    have hs_eq : L ^ (A₀ + (A + 25) + A) = L ^ A₀ * L ^ (A + 25) * L ^ A := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0]
    rw [le_div_iff₀ (by positivity)]
    calc C₀ * (L ^ A₀ * (2 + 2 * L ^ (A + 25))) ^ ((1:ℝ)/10000) * Real.exp (-(737/1000000) * L) *
          (2 * L ^ A)
        ≤ C₀ * (4 * (L ^ A₀ * L ^ (A + 25))) * Real.exp (-(737/1000000) * L) * (2 * L ^ A) := by
          gcongr
          exact hBpow.trans hBle
      _ = 8 * C₀ * (L ^ (A₀ + (A + 25) + A) * Real.exp (-(737/1000000) * L)) := by
          rw [hs_eq]; ring
      _ ≤ 8 * C₀ * (1 / (8 * C₀)) := by gcongr
      _ = 1 := by field_simp
  · have hyt : (L ^ ((1:ℝ)/4)) ^ (4 * ((9:ℝ)/2 + A)) = L ^ ((9:ℝ)/2) * L ^ A := by
      rw [← Real.rpow_mul hL0.le, show (1:ℝ)/4 * (4 * ((9:ℝ)/2 + A)) = (9:ℝ)/2 + A by ring,
        Real.rpow_add hL0]
    rw [le_div_iff₀ (by positivity)]
    calc K * L ^ ((9:ℝ)/2) * (2 * Real.exp (-(1/3200) * L ^ ((1:ℝ)/4))) * (2 * L ^ A)
        = 4 * K * ((L ^ ((1:ℝ)/4)) ^ (4 * ((9:ℝ)/2 + A)) *
            Real.exp (-(1/3200) * L ^ ((1:ℝ)/4))) := by
          rw [hyt]; ring
      _ ≤ 4 * K * (1 / (4 * K)) := by gcongr
      _ = 1 := by field_simp
end

section
theorem cm_main_le (A A₀ C₀ : ℝ) (hC₀ : 0 < C₀) (H q Q U T : ℕ) (τ : ℝ)
    (hH : 4 ≤ H) (hL : 1 ≤ Real.log (H:ℝ))
    (hq : (q:ℝ) ≤ (Real.log (H:ℝ)) ^ A₀) (hQ : (Q:ℝ) ≤ (q:ℝ) * (H:ℝ))
    (hτ : |τ| ≤ 2 * (Real.log (H:ℝ)) ^ (A + 25))
    (hU : (H:ℝ) ^ ((1:ℝ)/200) ≤ (U:ℝ)) (hT : (T:ℝ) ≤ (U:ℝ) ^ ((1:ℝ)/16)) :
    C₀ * ((Q:ℝ) * (H:ℝ) * (2 + |τ|)) ^ ((1:ℝ)/10000) * (T:ℝ) *
        (U:ℝ) ^ (GoldbachQuasiRh.q0a (1/2:ℝ) + (1:ℝ)/10000) ≤
      (U:ℝ) * (C₀ * ((Real.log (H:ℝ)) ^ A₀ * (2 + 2 * (Real.log (H:ℝ)) ^ (A + 25))) ^ ((1:ℝ)/10000) *
        Real.exp (-(737/1000000) * Real.log (H:ℝ))) := by
  have hq0 : GoldbachQuasiRh.q0a (1/2:ℝ) = 3/4 := by
    unfold GoldbachQuasiRh.q0a; norm_num
  rw [hq0]
  set L := Real.log (H:ℝ) with hLdef
  set P := L ^ A₀ * (2 + 2 * L ^ (A + 25)) with hPdef
  have hH4 : (4:ℝ) ≤ (H:ℝ) := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ (H:ℝ) := by linarith
  have hH0 : (0:ℝ) < (H:ℝ) := by linarith
  have hL0 : 0 < L := by linarith
  have hHe1 : (1:ℝ) ≤ (H:ℝ) ^ ((1:ℝ)/200) := Real.one_le_rpow hH1 (by norm_num)
  have hHe0 : (0:ℝ) < (H:ℝ) ^ ((1:ℝ)/200) := by linarith
  have hU1 : (1:ℝ) ≤ (U:ℝ) := le_trans hHe1 hU
  have hU0 : (0:ℝ) < (U:ℝ) := by linarith
  have hLA0 : 0 < L ^ A₀ := Real.rpow_pos_of_pos hL0 A₀
  have hLA : 0 < L ^ (A + 25) := Real.rpow_pos_of_pos hL0 (A + 25)
  have hP0 : 0 < P := by positivity
  have hQHt : (Q:ℝ) * (H:ℝ) * (2 + |τ|) ≤ P * (H:ℝ) ^ 2 := by
    have h1 : (Q:ℝ) ≤ L ^ A₀ * (H:ℝ) := le_trans hQ (mul_le_mul_of_nonneg_right hq hH0.le)
    have h2 : (2 + |τ|) ≤ 2 + 2 * L ^ (A + 25) := by linarith
    calc (Q:ℝ) * (H:ℝ) * (2 + |τ|)
        ≤ (L ^ A₀ * (H:ℝ)) * (H:ℝ) * (2 + 2 * L ^ (A + 25)) := by gcongr
      _ = P * (H:ℝ) ^ 2 := by rw [hPdef]; ring
  have hHpow : ((H:ℝ) ^ 2) ^ ((1:ℝ)/10000) ≤ (U:ℝ) ^ ((1:ℝ)/25) := by
    calc ((H:ℝ) ^ 2) ^ ((1:ℝ)/10000) = ((H:ℝ) ^ ((1:ℝ)/200)) ^ ((1:ℝ)/25) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le, ← Real.rpow_mul hH0.le]
          norm_num
      _ ≤ (U:ℝ) ^ ((1:ℝ)/25) := Real.rpow_le_rpow hHe0.le hU (by norm_num)
  have hXe : ((Q:ℝ) * (H:ℝ) * (2 + |τ|)) ^ ((1:ℝ)/10000) ≤ P ^ ((1:ℝ)/10000) * (U:ℝ) ^ ((1:ℝ)/25) := by
    calc ((Q:ℝ) * (H:ℝ) * (2 + |τ|)) ^ ((1:ℝ)/10000)
        ≤ (P * (H:ℝ) ^ 2) ^ ((1:ℝ)/10000) := Real.rpow_le_rpow (by positivity) hQHt (by norm_num)
      _ = P ^ ((1:ℝ)/10000) * ((H:ℝ) ^ 2) ^ ((1:ℝ)/10000) := Real.mul_rpow hP0.le (by positivity)
      _ ≤ P ^ ((1:ℝ)/10000) * (U:ℝ) ^ ((1:ℝ)/25) :=
          mul_le_mul_of_nonneg_left hHpow (by positivity)
  have hUexp : (U:ℝ) ^ ((1:ℝ)/25) * (U:ℝ) ^ ((1:ℝ)/16) * (U:ℝ) ^ ((3:ℝ)/4 + (1:ℝ)/10000)
      = (U:ℝ) * (U:ℝ) ^ (-(737:ℝ)/5000) := by
    calc (U:ℝ) ^ ((1:ℝ)/25) * (U:ℝ) ^ ((1:ℝ)/16) * (U:ℝ) ^ ((3:ℝ)/4 + (1:ℝ)/10000)
        = (U:ℝ) ^ ((1:ℝ)/25 + (1:ℝ)/16 + ((3:ℝ)/4 + (1:ℝ)/10000)) := by
          rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
      _ = (U:ℝ) ^ ((1:ℝ) + (-(737:ℝ)/5000)) := by norm_num
      _ = (U:ℝ) * (U:ℝ) ^ (-(737:ℝ)/5000) := by
          rw [Real.rpow_add hU0, Real.rpow_one]
  have hUneg : (U:ℝ) ^ (-(737:ℝ)/5000) ≤ Real.exp (-(737/1000000) * L) := by
    calc (U:ℝ) ^ (-(737:ℝ)/5000) ≤ ((H:ℝ) ^ ((1:ℝ)/200)) ^ (-(737:ℝ)/5000) :=
          Real.rpow_le_rpow_of_nonpos hHe0 hU (by norm_num)
      _ = (H:ℝ) ^ ((1:ℝ)/200 * (-(737:ℝ)/5000)) := by rw [← Real.rpow_mul hH0.le]
      _ = Real.exp (L * ((1:ℝ)/200 * (-(737:ℝ)/5000))) := by rw [Real.rpow_def_of_pos hH0]
      _ = Real.exp (-(737/1000000) * L) := by ring_nf
  calc C₀ * ((Q:ℝ) * (H:ℝ) * (2 + |τ|)) ^ ((1:ℝ)/10000) * (T:ℝ) * (U:ℝ) ^ (3/4 + (1:ℝ)/10000)
      ≤ C₀ * (P ^ ((1:ℝ)/10000) * (U:ℝ) ^ ((1:ℝ)/25)) * (U:ℝ) ^ ((1:ℝ)/16)
          * (U:ℝ) ^ (3/4 + (1:ℝ)/10000) := by gcongr
    _ = C₀ * P ^ ((1:ℝ)/10000) * ((U:ℝ) ^ ((1:ℝ)/25) * (U:ℝ) ^ ((1:ℝ)/16)
          * (U:ℝ) ^ ((3:ℝ)/4 + (1:ℝ)/10000)) := by ring
    _ = C₀ * P ^ ((1:ℝ)/10000) * ((U:ℝ) * (U:ℝ) ^ (-(737:ℝ)/5000)) := by rw [hUexp]
    _ ≤ C₀ * P ^ ((1:ℝ)/10000) * ((U:ℝ) * Real.exp (-(737/1000000) * L)) := by gcongr
    _ = (U:ℝ) * (C₀ * P ^ ((1:ℝ)/10000) * Real.exp (-(737/1000000) * L)) := by ring
end

section
theorem cm_tail_le (K : ℝ) (hK : 0 < K) (H U Z T : ℕ) (hL : 1 ≤ Real.log (H:ℝ))
    (hZ : Z = ⌊Real.exp ((Real.log (H:ℝ)) ^ ((3:ℝ)/4))⌋₊) (hZ8 : 8 ≤ Z)
    (hT : T = ⌊(U:ℝ) ^ ((1:ℝ)/16)⌋₊)
    (hU : (H:ℝ) ^ ((1:ℝ)/200) ≤ (U:ℝ)) :
    (U:ℝ) * (K * (Real.log (Z:ℝ)) ^ 6 * (T:ℝ) ^ (-(1/Real.log (Z:ℝ)))) ≤
      (U:ℝ) * (K * (Real.log (H:ℝ)) ^ ((9:ℝ)/2) *
        (2 * Real.exp (-(1/3200) * (Real.log (H:ℝ)) ^ ((1:ℝ)/4)))) := by
  set L := Real.log (H:ℝ)
  have hL0 : 0 < L := by linarith
  have hZ8r : (8:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hZ8
  have hZpos : (0:ℝ) < (Z:ℝ) := by linarith
  have hlogZpos : 0 < Real.log (Z:ℝ) := Real.log_pos (by linarith)
  have hZle : (Z:ℝ) ≤ Real.exp (L ^ ((3:ℝ)/4)) := by
    rw [hZ]
    exact Nat.floor_le (Real.exp_pos _).le
  have hlogZle : Real.log (Z:ℝ) ≤ L ^ ((3:ℝ)/4) :=
    calc Real.log (Z:ℝ) ≤ Real.log (Real.exp (L ^ ((3:ℝ)/4))) := Real.log_le_log hZpos hZle
      _ = L ^ ((3:ℝ)/4) := Real.log_exp _
  have hpow : (Real.log (Z:ℝ)) ^ 6 ≤ L ^ ((9:ℝ)/2) :=
    calc (Real.log (Z:ℝ)) ^ 6 ≤ (L ^ ((3:ℝ)/4)) ^ 6 := pow_le_pow_left₀ hlogZpos.le hlogZle 6
      _ = (L ^ ((3:ℝ)/4)) ^ ((6:ℕ):ℝ) := (Real.rpow_natCast _ 6).symm
      _ = L ^ ((3:ℝ)/4 * ((6:ℕ):ℝ)) := (Real.rpow_mul hL0.le _ _).symm
      _ = L ^ ((9:ℝ)/2) := by norm_num
  have hH1 : (1:ℝ) < (H:ℝ) := by
    by_contra h
    have h' : L ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (not_lt.mp h)
    linarith
  have hHpos : (0:ℝ) < (H:ℝ) := by linarith
  have hHrpow1 : (1:ℝ) ≤ (H:ℝ) ^ ((1:ℝ)/200) := Real.one_le_rpow hH1.le (by norm_num)
  have hU1 : (1:ℝ) ≤ (U:ℝ) := le_trans hHrpow1 hU
  have hUpos : (0:ℝ) < (U:ℝ) := by linarith
  have hlogU : L / 200 ≤ Real.log (U:ℝ) :=
    calc L / 200 = (1/200) * L := by ring
      _ = Real.log ((H:ℝ) ^ ((1:ℝ)/200)) := (Real.log_rpow hHpos _).symm
      _ ≤ Real.log (U:ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hHpos _) hU
  have hU16 : (1:ℝ) ≤ (U:ℝ) ^ ((1:ℝ)/16) := Real.one_le_rpow hU1 (by norm_num)
  have hT1 : 1 ≤ T := by
    rw [hT]
    exact Nat.le_floor (by simpa using hU16)
  have hT1r : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT1
  have hTpos : (0:ℝ) < (T:ℝ) := by linarith
  have hTlt : (U:ℝ) ^ ((1:ℝ)/16) < (T:ℝ) + 1 := by
    rw [hT]
    exact Nat.lt_floor_add_one _
  have h2T : (U:ℝ) ^ ((1:ℝ)/16) < 2 * (T:ℝ) := by linarith
  have hlogT : L / 3200 - Real.log 2 ≤ Real.log (T:ℝ) := by
    have h1 : Real.log ((U:ℝ) ^ ((1:ℝ)/16)) ≤ Real.log (2 * (T:ℝ)) :=
      Real.log_le_log (Real.rpow_pos_of_pos hUpos _) h2T.le
    rw [Real.log_rpow hUpos, Real.log_mul (by norm_num) hTpos.ne'] at h1
    linarith
  have hlogT0 : 0 ≤ Real.log (T:ℝ) := Real.log_nonneg hT1r
  set M := L ^ ((3:ℝ)/4) with hM
  set N := L ^ ((1:ℝ)/4) with hN
  have hMN : M * N = L := by
    rw [hM, hN, ← Real.rpow_add hL0]
    norm_num
  have hM1 : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hMpos : 0 < M := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key : N / 3200 - Real.log 2 ≤ Real.log (T:ℝ) / Real.log (Z:ℝ) :=
    calc N / 3200 - Real.log 2 ≤ N / 3200 - Real.log 2 / M := by
          have h3 : Real.log 2 / M ≤ Real.log 2 := div_le_self hlog2 hM1
          linarith
      _ = (L / 3200 - Real.log 2) / M := by
          rw [← hMN]
          field_simp
      _ ≤ Real.log (T:ℝ) / M := div_le_div_of_nonneg_right hlogT hMpos.le
      _ ≤ Real.log (T:ℝ) / Real.log (Z:ℝ) := div_le_div_of_nonneg_left hlogT0 hlogZpos hlogZle
  have hexpo : Real.log (T:ℝ) * (-(1/Real.log (Z:ℝ))) ≤ Real.log 2 + (-(1/3200) * N) :=
    calc Real.log (T:ℝ) * (-(1/Real.log (Z:ℝ))) = -(Real.log (T:ℝ) / Real.log (Z:ℝ)) := by ring
      _ ≤ -(N / 3200 - Real.log 2) := neg_le_neg key
      _ = Real.log 2 + (-(1/3200) * N) := by ring
  have hTbound : (T:ℝ) ^ (-(1/Real.log (Z:ℝ))) ≤ 2 * Real.exp (-(1/3200) * N) :=
    calc (T:ℝ) ^ (-(1/Real.log (Z:ℝ)))
        = Real.exp (Real.log (T:ℝ) * (-(1/Real.log (Z:ℝ)))) := Real.rpow_def_of_pos hTpos _
      _ ≤ Real.exp (Real.log 2 + (-(1/3200) * N)) := Real.exp_le_exp.mpr hexpo
      _ = 2 * Real.exp (-(1/3200) * N) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hmain : (Real.log (Z:ℝ)) ^ 6 * (T:ℝ) ^ (-(1/Real.log (Z:ℝ))) ≤
      L ^ ((9:ℝ)/2) * (2 * Real.exp (-(1/3200) * N)) :=
    mul_le_mul hpow hTbound (Real.rpow_nonneg hTpos.le _) (Real.rpow_nonneg hL0.le _)
  have hUK : 0 ≤ (U:ℝ) * K := by positivity
  calc (U:ℝ) * (K * (Real.log (Z:ℝ)) ^ 6 * (T:ℝ) ^ (-(1/Real.log (Z:ℝ))))
      = (U:ℝ) * K * ((Real.log (Z:ℝ)) ^ 6 * (T:ℝ) ^ (-(1/Real.log (Z:ℝ)))) := by ring
    _ ≤ (U:ℝ) * K * (L ^ ((9:ℝ)/2) * (2 * Real.exp (-(1/3200) * N))) :=
        mul_le_mul_of_nonneg_left hmain hUK
    _ = (U:ℝ) * (K * L ^ ((9:ℝ)/2) * (2 * Real.exp (-(1/3200) * N))) := by ring
end

end ChowlaMajorArcRM

theorem Conjectures.Goldbach.ChowlaMajorArcRoughMoebius
    (hGRH : ChowlaMajorArcRM.DirichletGRH) :
(
by
  classical
  exact ∀ A A₀ : ℝ, 0 < A → 0 < A₀ →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log (H : ℝ)) ^ A₀ →
    ∀ Q : ℕ, [NeZero Q] → Q ∣ q * H →
    ∀ (χ : DirichletCharacter ℂ Q),
    ∀ τ : ℝ, |τ| ≤ 2 * (Real.log (H : ℝ)) ^ (A + 25) →
    ∀ U : ℕ, (H : ℝ) ^ ((1 : ℝ) / 200) ≤ (U : ℝ) → (U : ℝ) ≤ 2 * (H : ℝ) →
      let z := Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
      ‖∑ m ∈ (Finset.Icc 1 U).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * χ (m : ZMod Q) *
          ((m : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ≤
        C * (U : ℝ) / (Real.log (H : ℝ)) ^ A
) := by
  intro A A₀ hA hA₀
  obtain ⟨C₀, hC₀, hdec⟩ := ChowlaMajorArcRM.cm_qdp (Θ := (1/2:ℝ)) (eps := (1/10000:ℝ))
    (by norm_num) (by norm_num) (ChowlaMajorArcRM.cm_q7f hGRH) (by norm_num)
  obtain ⟨K, hK, hrk⟩ := ChowlaMajorArcRM.cm_rankin
  obtain ⟨L₀, hL₀1, hev⟩ := ChowlaMajorArcRM.cm_eventually A A₀ C₀ K hA hA₀ (by linarith) hK
  refine ⟨1, one_pos, max 4 ⌈Real.exp L₀⌉₊, le_max_left _ _, ?_⟩
  intro H hH _hEven q _hq1 hqL Q _ hQ χ τ hτ U hU1 _hU2 z
  have hH4 : 4 ≤ H := le_trans (le_max_left _ _) hH
  have hHpos : (0:ℝ) < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hLge : L₀ ≤ Real.log (H:ℝ) := by
    have h1 : Real.exp L₀ ≤ (H:ℝ) := by
      have h3 := Nat.le_ceil (Real.exp L₀)
      have h2 : ((⌈Real.exp L₀⌉₊ : ℕ) : ℝ) ≤ (H:ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hH
      linarith
    rw [Real.le_log_iff_exp_le hHpos]
    exact h1
  obtain ⟨hZ8r, hmainev, htailev⟩ := hev (Real.log (H:ℝ)) hLge
  have hL1 : 1 ≤ Real.log (H:ℝ) := le_trans hL₀1 hLge
  have : NeZero H := ⟨by omega⟩
  have hU1r : (1:ℝ) ≤ (U:ℝ) :=
    le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ H by omega)) (by norm_num)) hU1
  have hUge1 : 1 ≤ U := by exact_mod_cast hU1r
  have hUpow1 : (1:ℝ) ≤ (U:ℝ) ^ ((1:ℝ)/16) := Real.one_le_rpow hU1r (by norm_num)
  have hUpowle : (U:ℝ) ^ ((1:ℝ)/16) ≤ (U:ℝ) := by
    calc (U:ℝ) ^ ((1:ℝ)/16) ≤ (U:ℝ) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hU1r (by norm_num)
      _ = (U:ℝ) := Real.rpow_one _
  have hT1 : 1 ≤ ⌊(U:ℝ) ^ ((1:ℝ)/16)⌋₊ := Nat.le_floor (by exact_mod_cast hUpow1)
  have hTU : ⌊(U:ℝ) ^ ((1:ℝ)/16)⌋₊ ≤ U := by
    have h := Nat.floor_le_floor (R := ℝ) hUpowle
    rwa [Nat.floor_natCast] at h
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hZ8 : 8 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hZ8r)
  rw [ChowlaMajorArcRM.cm_bridge H Q U χ τ z hz0 _ (fun m => Iff.rfl)]
  have hb := hdec Q H U ⌊z⌋₊ ⌊(U:ℝ) ^ ((1:ℝ)/16)⌋₊ hUge1 hT1 hTU χ τ _
    (hrk ⌊z⌋₊ ⌊(U:ℝ) ^ ((1:ℝ)/16)⌋₊ U hZ8 hT1)
  have hQle : (Q:ℝ) ≤ (q:ℝ) * (H:ℝ) := by
    have hqH : 0 < q * H := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast Nat.le_of_dvd hqH hQ
  have hm := ChowlaMajorArcRM.cm_main_le A A₀ C₀ (by linarith) H q Q U ⌊(U:ℝ) ^ ((1:ℝ)/16)⌋₊ τ
    hH4 hL1 hqL hQle hτ hU1 (Nat.floor_le (by positivity))
  have ht := ChowlaMajorArcRM.cm_tail_le K hK H U ⌊z⌋₊ ⌊(U:ℝ) ^ ((1:ℝ)/16)⌋₊ hL1 rfl hZ8 rfl hU1
  have hU0 : (0:ℝ) ≤ (U:ℝ) := by positivity
  have hLA : 0 < Real.log (H:ℝ) ^ A := Real.rpow_pos_of_pos (by linarith) A
  calc _ ≤ _ := hb
    _ ≤ _ := add_le_add hm ht
    _ ≤ (U:ℝ) * (1 / (2 * Real.log (H:ℝ) ^ A)) + (U:ℝ) * (1 / (2 * Real.log (H:ℝ) ^ A)) := by
        gcongr
    _ = 1 * (U:ℝ) / Real.log (H:ℝ) ^ A := by
        field_simp
        ring
