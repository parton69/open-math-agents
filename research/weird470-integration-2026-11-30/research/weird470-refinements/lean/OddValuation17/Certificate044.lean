import OddValuation17.Certificate043

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk352 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 21275 28272 471 2) chunk351) D) (E (J 831 D) D)) D) (E (J 843 D) D)) (E (J 849 D) D)) D) (E (J 863 D) D)) D) D) D) (E (J 893 D) D)) D) D) (E (J 919 D) D)) D) (E (J 937 D) D)) D) D) (E (J 965 D) D)) (E (J 975 D) D)) D) D) D) D) (E (J 1031 D) D)) (E (J 1043 D) D)) D) D) D) D) (E (J 1109 D) D)) D) D) D) (E (J 1173 D) D)) D) (E (J 1209 D) D)) D) D) D) (E (J 1289 D) D)) D) D) (E (J 1359 D) D)) D) (E (J 1413 D) D)) D) D) (E (J 1503 D) D)) D) D) (E (J 1607 D) D)) D) D) D) (E (J 1781 D) D)) D) D) (E (J 1945 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk352 : (State.search 21275 28272 353 2).Closed :=
  checkCertificate_sound cert_chunk352 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk353 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk353 : (State.search 13225 17143 81 3).Closed :=
  checkCertificate_sound cert_chunk353 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk354 : Certificate := (P (P (P (P (S (State.search 13225 17143 81 3) chunk353) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 185 D) D)) D) D) D) (E (J 225 D) D)) D) D) (E (J 273 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 229 D) D)) D) D) D) (E (J 291 D) D)) D) D) (E (J 381 D) D)) D) (E (J 495 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk354 : (State.search 13225 17143 73 3).Closed :=
  checkCertificate_sound cert_chunk354 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk355 : Certificate := (P (P (P (S (State.search 13225 17143 73 3) chunk354) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 203 D) D)) D) (E (J 219 D) D)) (E (J 229 D) D)) D) (E (J 253 D) D)) D) D) D) (E (J 329 D) D)) D) D) (E (J 447 D) D)) D) (E (J 611 D) D)) D) D) (E (J 1641 D) D)) D)) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) (E (J 173 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) (E (J 451 D) D)) D) D) (E (J 709 D) D)) D) (E (J 1239 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk355 : (State.search 13225 17143 67 3).Closed :=
  checkCertificate_sound cert_chunk355 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk356 : Certificate := (P (P (P (P (S (State.search 13225 17143 67 3) chunk355) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 171 D) D)) D) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) (E (J 189 D) D)) D) D) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) (E (J 231 D) D)) D) (E (J 243 D) D)) D) D) D) D) D) D) (E (J 319 D) D)) D) (E (J 355 D) D)) (E (J 379 D) D)) D) (E (J 439 D) D)) (E (J 479 D) D)) D) (E (J 593 D) D)) D) D) D) (E (J 1303 D) D)) D) D)) D)) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) D) D) (E (J 183 D) D)) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) D) D) (E (J 237 D) D)) (E (J 243 D) D)) D) D) (E (J 263 D) D)) D) (E (J 281 D) D)) D) D) D) D) D) D) (E (J 387 D) D)) D) (E (J 441 D) D)) (E (J 477 D) D)) D) (E (J 577 D) D)) (E (J 649 D) D)) D) (E (J 879 D) D)) D) D) D) (E (J 4531 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk356 : (State.search 13225 17143 59 3).Closed :=
  checkCertificate_sound cert_chunk356 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk357 : Certificate := (P (P (P (P (P (S (State.search 13225 17143 59 3) chunk356) D) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 221 D) D)) (E (J 225 D) D)) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 249 D) D)) (E (J 253 D) D)) D) D) (E (J 267 D) D)) D) D) (E (J 283 D) D)) D) (E (J 295 D) D)) D) D) (E (J 315 D) D)) D) D) (E (J 343 D) D)) (E (J 355 D) D)) D) D) D) D) (E (J 427 D) D)) (E (J 447 D) D)) D) D) (E (J 525 D) D)) D) (E (J 599 D) D)) D) D) D) D) D) D) (E (J 1431 D) D)) D) (E (J 2655 D) D)) (E (J 4839 D) D)) D)) (E (J 107 D) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk357 : (State.search 13225 17143 49 3).Closed :=
  checkCertificate_sound cert_chunk357 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk358 : Certificate := (P (P (P (S (State.search 13225 17143 49 3) chunk357) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 357 D) D)) (E (J 363 D) D)) D) (E (J 373 D) D)) D) D) D) D) D) (E (J 413 D) D)) D) D) D) D) D) (E (J 467 D) D)) (E (J 479 D) D)) D) (E (J 505 D) D)) (E (J 519 D) D)) D) D) D) D) (E (J 609 D) D)) (E (J 633 D) D)) D) D) (E (J 723 D) D)) D) D) (E (J 849 D) D)) D) (E (J 969 D) D)) D) D) (E (J 1251 D) D)) D) D) (E (J 1827 D) D)) (E (J 2179 D) D)) D) D) D) D)) (E (J 147 D) D))) D) (E (J 191 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1075 D) D)) D) (E (J 1171 D) D)) (E (J 1225 D) D)) D) (E (J 1355 D) D)) D) D) D) D) D) (E (J 2067 D) D)) D) D) D) D) D) (E (J 5023 D) D)) (E (J 6743 D) D)) D) (E (J 22913 D) D))) (E (J 213 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk358 : (State.search 13225 17143 43 3).Closed :=
  checkCertificate_sound cert_chunk358 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk359 : Certificate := (E (J 31 (P (P (P (P (S (State.search 575 744 41 3) chunk350) D) (E (J 297 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 21275 28272 353 2) chunk352) D) (E (J 2075 D) D)) (E (J 2149 D) D)) D) D) D) D) (E (J 2631 D) D)) D) D) (E (J 3065 D) D)) D) D) D) D) D) D) (E (J 5175 D) D)) D) (E (J 6533 D) D)) (E (J 7543 D) D)) D) (E (J 11013 D) D)) D) D) D) D)) (E (J 379 D) (E (J 381 D) D)))) D) D)) (E (J 33 (P (P (P (P (S (State.search 13225 17143 43 3) chunk358) (E (J 243 D) (E (J 283 D) D))) D) (E (J 651 D) (E (J 1215 D) D))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) (E (J 193 D) D)) (E (J 247 D) D)) D) (E (J 687 D) D))) (E (J 35 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk359 : (State.power 25 31 23 1 3).Closed :=
  checkCertificate_sound cert_chunk359 _ (by decide +kernel)

end OddValuation17
