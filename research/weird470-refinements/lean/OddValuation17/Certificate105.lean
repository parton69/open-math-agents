import OddValuation17.Certificate104

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk840 : Certificate := (P (P (P (P (P (P (S (State.search 19747 25536 59 3) chunk839) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 173 D) D)) D) D) (E (J 179 D) D)) D) D) (E (J 189 D) D)) (E (J 191 D) D)) D) D) D) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) (E (J 233 D) D)) D) (E (J 245 D) D)) D) D) D) D) D) D) (E (J 323 D) D)) D) (E (J 361 D) D)) (E (J 385 D) D)) D) (E (J 445 D) D)) (E (J 487 D) D)) D) (E (J 607 D) D)) D) D) D) (E (J 1371 D) D)) D) D)) D)) D) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 221 D) D)) (E (J 223 D) D)) D) (E (J 229 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 279 D) D)) D) (E (J 291 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 421 D) D)) (E (J 441 D) D)) D) D) (E (J 515 D) D)) D) (E (J 589 D) D)) D) D) D) D) D) D) (E (J 1369 D) D)) D) (E (J 2447 D) D)) (E (J 4189 D) D)) D)) (E (J 109 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk840 : (State.search 19747 25536 47 3).Closed :=
  checkCertificate_sound cert_chunk840 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk841 : Certificate := (P (P (P (S (State.search 19747 25536 47 3) chunk840) D) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 385 D) D)) (E (J 393 D) D)) D) (E (J 409 D) D)) (E (J 419 D) D)) D) D) D) D) (E (J 477 D) D)) (E (J 491 D) D)) D) D) (E (J 543 D) D)) D) D) (E (J 611 D) D)) D) (E (J 671 D) D)) D) D) (E (J 795 D) D)) D) D) (E (J 995 D) D)) (E (J 1091 D) D)) D) D) D) D) (E (J 2291 D) D)) (E (J 3011 D) D)) D) D) (E (J 3101803 D) D))) (E (J 139 D) D))) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 673 D) D)) (E (J 697 D) D)) D) (E (J 751 D) D)) (E (J 783 D) D)) D) D) D) D) (E (J 1013 D) D)) (E (J 1079 D) D)) D) D) (E (J 1363 D) D)) D) D) (E (J 1899 D) D)) D) (E (J 2627 D) D)) D) D) (E (J 6771 D) D)) D)) (E (J 167 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk841 : (State.search 19747 25536 41 3).Closed :=
  checkCertificate_sound cert_chunk841 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk842 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E D D)) D) (E (J 111 D) D)) D)) D) (E (P (P (P (P (P (P D (E D D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 131 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 213 D) D)) D) D) (E (J 257 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk842 : (State.search 18473 23940 79 3).Closed :=
  checkCertificate_sound cert_chunk842 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk843 : Certificate := (P (P (P (P (S (State.search 18473 23940 79 3) chunk842) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 349 D) D)) D) (E (J 443 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 237 D) D)) D) D) D) (E (J 305 D) D)) D) D) (E (J 403 D) D)) D) (E (J 533 D) D)) D) D) (E (J 1177 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk843 : (State.search 18473 23940 71 3).Closed :=
  checkCertificate_sound cert_chunk843 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk844 : Certificate := (P (P (P (P (P (S (State.search 18473 23940 71 3) chunk843) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 155 D) D)) (E (J 157 D) D)) D) D) (E (J 165 D) D)) D) (E (J 173 D) D)) D) D) D) D) D) D) (E (J 207 D) D)) D) (E (J 223 D) D)) (E (J 231 D) D)) D) (E (J 251 D) D)) (E (J 265 D) D)) D) (E (J 297 D) D)) D) D) D) (E (J 407 D) D)) D) D) (E (J 605 D) D)) D) (E (J 953 D) D)) D) D) (E (J 47963 D) D))) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 179 D) D)) (E (J 181 D) D)) D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 297 D) D)) D) (E (J 327 D) D)) (E (J 347 D) D)) D) (E (J 397 D) D)) (E (J 429 D) D)) D) (E (J 519 D) D)) D) D) D) (E (J 991 D) D)) D) D) (E (J 4881 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk844 : (State.search 18473 23940 61 3).Closed :=
  checkCertificate_sound cert_chunk844 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk845 : Certificate := (P (P (P (P (S (State.search 18473 23940 61 3) chunk844) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) (E (J 201 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 229 D) D)) D) D) (E (J 247 D) D)) D) (E (J 263 D) D)) D) D) D) D) D) D) (E (J 353 D) D)) D) (E (J 399 D) D)) (E (J 429 D) D)) D) (E (J 507 D) D)) (E (J 561 D) D)) D) (E (J 725 D) D)) D) D) D) (E (J 2167 D) D)) D)) D)) D) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 213 D) D)) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) (E (J 275 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 317 D) D)) (E (J 327 D) D)) D) D) D) D) (E (J 387 D) D)) (E (J 403 D) D)) D) D) (E (J 465 D) D)) D) (E (J 525 D) D)) D) D) D) D) D) D) (E (J 1065 D) D)) D) (E (J 1621 D) D)) (E (J 2237 D) D)) D) (E (J 11423 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk845 : (State.search 18473 23940 53 3).Closed :=
  checkCertificate_sound cert_chunk845 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk846 : Certificate := (P (P (P (P (P (S (State.search 18473 23940 53 3) chunk845) D) D) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 421 D) D)) (E (J 429 D) D)) D) (E (J 449 D) D)) (E (J 461 D) D)) D) D) D) D) (E (J 531 D) D)) (E (J 549 D) D)) D) D) (E (J 615 D) D)) D) D) (E (J 705 D) D)) D) (E (J 785 D) D)) D) D) (E (J 963 D) D)) D) D) (E (J 1269 D) D)) (E (J 1429 D) D)) D) D) D) D) (E (J 4551 D) D)) (E (J 8663 D) D)) D)) (E (J 143 D) D))) D) (E (J 181 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1381 D) D)) D) D) D) D) D) (E (J 2275 D) D)) (E (J 2571 D) D)) D) (E (J 3519 D) D)) (E (J 4345 D) D)) D) D) D) D)) (E (J 201 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk846 : (State.search 18473 23940 43 3).Closed :=
  checkCertificate_sound cert_chunk846 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk847 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 153 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P D D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) (E (J 171 D) D)) D) D) D) D) (E (J 187 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 171 D) D)) D) D) (E (J 179 D) D)) (E (J 181 D) D)) D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) (E (J 189 D) D)) D) D) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) (E (J 231 D) D)) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk847 : (State.search 14651 19152 125 3).Closed :=
  checkCertificate_sound cert_chunk847 _ (by decide +kernel)

end OddValuation17
