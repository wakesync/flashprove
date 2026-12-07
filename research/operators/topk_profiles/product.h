// SPDX-License-Identifier: Apache-2.0
// Research-only: research/operators/moe_topk/product.h (wide affine rows on the shared committed
// product oracle, toy PSC/IOPP) with these changes, and only these, for Issue #255:
//  * its own transcript label ("FPTP"), so proofs cannot be replayed across research relations;
//  * the plan text carries the verifier-selected profile tag and profile version, so a proof
//    made for one profile does not verify under another profile's statement.
#pragma once
#include "../affine_rows/product.h"
namespace blk {
constexpr u64 TOPK_LABEL=0x46505450ULL; // "FPTP"
struct TkRelation { std::vector<AffineTerm> terms; F target; };
inline void public_bytes(Writer &w,const TkRelation &a) { public_bytes(w,a.terms); public_bytes(w,a.target); }
inline const char *public_fault(const TkRelation &a);
inline const char *tk_fault(const TkRelation &a) {
  if(a.terms.empty() || a.terms.size()>512 || a.target.v>=P) return "invalid wide relation shape or target";
  for(const auto &t:a.terms) if(t.row>=3 || t.coefficient.v>=P) return "invalid wide relation term";
  return nullptr;
}
inline const char *public_fault(const TkRelation &a) { return tk_fault(a); }
inline Row tk_row(OracleId oracle,const TkRelation &a) {
  Row row; row.name="topk profile wide affine product relation";
  for(const auto &t:a.terms) row.add_unit(oracle,Part::MAIN,t.row+4*t.column,E::from(t.coefficient));
  row.target=E::from(a.target); return row;
}
struct TkRun { ToyRun product; std::vector<TkRelation> relations; };
inline TkRun tk_size(const Setting &set,unsigned log_len,unsigned log_n,unsigned mask_log_n,
    const std::vector<StageChoice> &further,std::vector<TkRelation> relations,u64 profile_tag,u64 profile_version) {
  BLK_REQUIRE(!relations.empty() && relations.size()<=(u64(1)<<23),"relation count out of range");
  BLK_REQUIRE(log_len>=1 && log_len<=22,"length out of range");
  for(const auto &a:relations) {
    BLK_REQUIRE(!tk_fault(a),"invalid wide relation");
    for(const auto &t:a.terms) BLK_REQUIRE(t.column<(u64(1)<<log_len),"wide column out of range");
  }
  auto product=coordinate_size_plan(set,log_len,log_n,mask_log_n,further,relations.size());
  product.shape.text=toy_text("research-topk-profiles-wide-affine-product-v1",set,
      {{"affine-relations",relations.size()},{"log-length",log_len},{"log-n",log_n},{"mask-log-n",mask_log_n},
       {"profile-tag",profile_tag},{"profile-version",profile_version}},further);
  return {std::move(product),std::move(relations)};
}
struct TkPublic { ToyPublic product; Public<std::vector<TkRelation>> relations; };
inline TkPublic tk_bind(Binder &b,const TkRun &run) {
  auto product=toy_bind_run(b,run.product);
  auto relations=b.statement("topk profile wide affine product relations v1",run.relations);
  return {product,relations};
}
inline void tk_rows(Statement &st,GroupId g,const std::vector<TkRelation> &relations) {
  BLK_REQUIRE(st.group(g).members.size()==1,"expected the product oracle only");
  const auto oracle=st.group(g).members[0];
  const unsigned bits=st.codes().base[st.group(g).code].log_ell();
  for(const auto &a:relations) {
    BLK_REQUIRE(!tk_fault(a),"invalid wide relation");
    for(const auto &t:a.terms) BLK_REQUIRE(t.column<(u64(1)<<bits),"wide column out of range");
    st.add_row(g,tk_row(oracle,a));
  }
}
inline bool tk_decide(VerifierRounds &ch,const TkPublic &in,Notes *notes) {
  VerifierContext vf(in.product.codes,ch); vf.notes=notes;
  GroupId g=0; FoldMask mask;
  if(!toy_verify_preamble(vf,in.product,g,mask)) return false;
  tk_rows(vf.st,g,ch.get(in.relations));
  if(!iopp_verify(vf,g,in.product.stages,in.product.choice,std::move(mask))) return false;
  vf.st.require_all_tested(); return true;
}
inline bool tk_verify(const TkRun &run,const u8 *proof,size_t bytes,const char **why=nullptr) {
  return run_verifier(TOPK_LABEL,run.product.plan,run,tk_bind,tk_decide,proof,bytes,why);
}
} // namespace blk
