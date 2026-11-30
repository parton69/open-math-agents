import OddValuation17.Certificate105

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk848 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 14651 19152 125 3) chunk847) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 205 D) D)) D) D) (E (J 215 D) D)) D) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 269 D) D)) D) D) (E (J 297 D) D)) D) (E (J 319 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 213 D) D)) D) (E (J 221 D) D)) D) D) (E (J 231 D) D)) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) D) D) D) (E (J 287 D) D)) (E (J 295 D) D)) D) D) (E (J 327 D) D)) D) (E (J 355 D) D)) D) D) D) D) D) D) (E (J 543 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk848 : (State.search 14651 19152 109 3).Closed :=
  checkCertificate_sound cert_chunk848 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk849 : Certificate := (P (P (P (S (State.search 14651 19152 109 3) chunk848) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 221 D) D)) D) (E (J 229 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 257 D) D)) (E (J 263 D) D)) D) D) D) D) (E (J 301 D) D)) (E (J 311 D) D)) D) D) (E (J 347 D) D)) D) (E (J 379 D) D)) D) D) D) D) D) D) (E (J 599 D) D)) D) (E (J 741 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 241 D) D)) D) (E (J 249 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 283 D) D)) (E (J 291 D) D)) D) D) D) D) (E (J 339 D) D)) (E (J 351 D) D)) D) D) (E (J 397 D) D)) D) (E (J 439 D) D)) D) D) D) D) D) D) (E (J 763 D) D)) D) (E (J 1011 D) D)) (E (J 1221 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk849 : (State.search 14651 19152 103 3).Closed :=
  checkCertificate_sound cert_chunk849 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk850 : Certificate := (P (P (P (S (State.search 14651 19152 103 3) chunk849) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 251 D) D)) D) (E (J 261 D) D)) D) D) (E (J 279 D) D)) D) D) (E (J 299 D) D)) (E (J 307 D) D)) D) D) D) D) (E (J 361 D) D)) (E (J 375 D) D)) D) D) (E (J 429 D) D)) D) (E (J 479 D) D)) D) D) D) D) D) D) (E (J 891 D) D)) D) (E (J 1251 D) D)) (E (J 1589 D) D)) D) (E (J 3713 D) D)) D)) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 265 D) D)) D) D) (E (J 281 D) D)) D) (E (J 293 D) D)) D) D) (E (J 315 D) D)) D) D) (E (J 341 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 423 D) D)) (E (J 443 D) D)) D) D) (E (J 519 D) D)) D) (E (J 593 D) D)) D) D) D) D) D) D) (E (J 1395 D) D)) D) (E (J 2535 D) D)) (E (J 4451 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk850 : (State.search 14651 19152 97 3).Closed :=
  checkCertificate_sound cert_chunk850 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk851 : Certificate := (P (P (P (P (P (P (P (S (State.search 14651 19152 97 3) chunk850) D) D) D) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 329 D) D)) D) D) (E (J 351 D) D)) D) D) (E (J 379 D) D)) D) (E (J 401 D) D)) D) D) (E (J 441 D) D)) D) D) (E (J 497 D) D)) (E (J 519 D) D)) D) D) D) D) (E (J 693 D) D)) (E (J 747 D) D)) D) D) (E (J 993 D) D)) D) (E (J 1303 D) D)) D) D) D) D) D)) D)) D) D) (E (J 127 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 435 D) D)) (E (J 447 D) D)) D) D) (E (J 489 D) D)) D) D) (E (J 543 D) D)) D) (E (J 591 D) D)) D) D) (E (J 685 D) D)) D) D) (E (J 829 D) D)) (E (J 893 D) D)) D) D) D) D) (E (J 1565 D) D)) (E (J 1871 D) D)) D) D) (E (J 4933 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk851 : (State.search 14651 19152 83 3).Closed :=
  checkCertificate_sound cert_chunk851 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk852 : Certificate := (P (P (P (P (P (P (S (State.search 14651 19152 83 3) chunk851) D) (E (J 137 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 589 D) D)) (E (J 611 D) D)) D) D) (E (J 693 D) D)) D) D) (E (J 809 D) D)) D) (E (J 919 D) D)) D) D) (E (J 1169 D) D)) D) D) (E (J 1655 D) D)) (E (J 1939 D) D)) D) D) D) D) (E (J 27585 D) D))) D)) D) D) (E (J 161 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1045 D) D)) D) D) D) D) (E (J 1497 D) D)) (E (J 1647 D) D)) D) D) (E (J 2413 D) D)) D) D) (E (J 4815 D) D)) D) (E (J 16221 D) D))) D)) (E (J 171 (P (P (P (P (P (P (P (P (P (P (P D (E (J 1589 D) D)) (E (J 1737 D) D)) D) D) D) D) (E (J 3477 D) D)) (E (J 4419 D) D)) D) D) (E (J 29781 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk852 : (State.search 14651 19152 71 3).Closed :=
  checkCertificate_sound cert_chunk852 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk853 : Certificate := (P (P (P (P (P (S (State.search 637 798 33 4) chunk836) (E (P (P (P (P (S (State.search 19747 25536 41 3) chunk841) D) (E (J 253 D) (E (J 309 D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) D) (E (J 115 D) D)) D) (E (J 151 D) D)) (E (J 181 D) D)) D) (E (J 341 D) D)) D)) D))) (E (J 33 (P (P (P (P (S (State.search 18473 23940 43 3) chunk846) (E (J 229 D) (E (J 265 D) D))) D) (E (J 563 D) (E (J 939 D) D))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 115 D) D)) D) D) (E (J 159 D) D)) D) (E (J 231 D) D)) (E (J 311 D) D)) D) (E (J 1599 D) D))) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (S (State.search 14651 19152 71 3) chunk852) D) (E (J 199 D) D)) D) D) (E (J 283 D) D)) (E (J 335 D) D)) D) D) (E (J 915 D) (E (J 1347 D) D))) D)) (E (J 55 (P (P (P (P (P D D) D) (E (J 583 D) D)) (E (J 855 D) D)) D)) (E (J 55 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk853 : (State.search 637 798 23 4).Closed :=
  checkCertificate_sound cert_chunk853 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk854 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 195 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 211 D) D)) D) D) D)) (E (P (P (P (P D (E (J 239 D) D)) D) D) (E (J 365 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P D D) (E (J 433 D) D)) D) D) (E (J 1165 D) D)) (E (J 3215 D) D))) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 357 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 443 D) D)) D) D) (E (J 1239 D) D)) D)) D) D) (E (J 65 (P (P (P D (E (J 835 D) D)) D) (E (J 2725 D) D))) D)) D) D) (E (J 77 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk854 : (State.search 8281 10431 43 4).Closed :=
  checkCertificate_sound cert_chunk854 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk855 : Certificate := (P (P (P (P (P (P (S (State.search 8281 10431 43 4) chunk854) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 591 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P D (E (J 507 D) D)) D) (E (J 873 D) D)) D) D)) D)) D) D) (E (J 69 (P (P D (E (J 2135 D) D)) (E (J 11397 D) D))) D)) D) D) (E (J 83 D) D)) D) (E (J 101 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 71 (P D (E (J 3037 D) D))) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) (E (J 137 D) D)) (E (J 163 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 245 D) D)) D) (E (J 469 D) D)) (E (J 981 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk855 : (State.search 8281 10431 31 4).Closed :=
  checkCertificate_sound cert_chunk855 _ (by decide +kernel)

end OddValuation17
