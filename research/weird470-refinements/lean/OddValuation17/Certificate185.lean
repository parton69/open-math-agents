import OddValuation17.Certificate184

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1480 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 129 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 147 D) D)) D) (E (J 163 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) (E (J 255 D) D)) (E (J 283 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 205 D) D)) D) D) (E (J 245 D) D)) D) (E (J 287 D) D)) D) D) (E (J 407 D) D)) (E (J 481 D) D)) D) (E (J 803 D) D)) D) D) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 229 D) D)) D) D) (E (J 283 D) D)) D) (E (J 341 D) D)) D) D) (E (J 523 D) D)) (E (J 655 D) D)) D) (E (J 1431 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1480 : (State.search 158249 204288 59 3).Closed :=
  checkCertificate_sound cert_chunk1480 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1481 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 171 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 207 D) D)) D) (E (J 237 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 191 D) D)) D) D) (E (J 225 D) D)) D) (E (J 261 D) D)) D) D) (E (J 357 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 227 D) D)) D) D) (E (J 277 D) D)) D) (E (J 333 D) D)) D) D) (E (J 509 D) D)) (E (J 631 D) D)) D) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 339 D) D)) D) D) (E (J 465 D) D)) D) (E (J 647 D) D)) D) D) (E (J 1927 D) D)) (E (J 7237 D) D))) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 415 D) D)) D) D) (E (J 623 D) D)) D) (E (J 1001 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1481 : (State.search 144781 187264 59 3).Closed :=
  checkCertificate_sound cert_chunk1481 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1482 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 211 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 221 D) D)) D) D) (E (J 271 D) D)) D) (E (J 323 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 243 D) D)) D) D) (E (J 301 D) D)) D) (E (J 369 D) D)) D) D) (E (J 593 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 303 D) D)) D) D) (E (J 401 D) D)) D) (E (J 531 D) D)) D) D) (E (J 1167 D) D)) (E (J 2103 D) D)) D) D)) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 543 D) D)) D) D) (E (J 961 D) D)) D) (E (J 2285 D) D)) D)) D)) (E (J 79 (P (P (P (P (P (P (P (P (P D (E (J 451 D) D)) D) D) D) (E (J 771 D) D)) D) D) (E (J 2025 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1482 : (State.search 138047 178752 59 3).Closed :=
  checkCertificate_sound cert_chunk1482 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1483 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 123 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 137 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 145 D) D)) D) D) (E (J 169 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 165 D) D)) D) (E (J 183 D) D)) D) D) (E (J 225 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 191 D) D)) D) (E (J 215 D) D)) D) D) (E (J 277 D) D)) (E (J 309 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 189 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) (E (J 257 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 213 D) D)) D) (E (J 243 D) D)) D) D) (E (J 325 D) D)) (E (J 371 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 247 D) D)) D) D) (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 617 D) D)) (E (J 805 D) D)) D) (E (J 2431 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1483 : (State.search 2821 3584 59 4).Closed :=
  checkCertificate_sound cert_chunk1483 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1484 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 197 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 275 D) D)) D) (E (J 329 D) D)) D) D) (E (J 497 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 277 D) D)) D) D) (E (J 355 D) D)) D) (E (J 453 D) D)) D) D) (E (J 847 D) D)) (E (J 1249 D) D)) D) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 461 D) D)) D) D) (E (J 733 D) D)) D) (E (J 1311 D) D)) D) D)) D)) (E (J 77 (P (P (P (P (P (P (P (P D D) D) (E (J 617 D) D)) D) D) (E (J 1221 D) D)) D) (E (J 4629 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1484 : (State.search 149513 193536 59 3).Closed :=
  checkCertificate_sound cert_chunk1484 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1485 : Certificate := (P (P (P (P (P (P (S (State.search 2821 3584 59 4) chunk1483) D) D) (E (P (P (S (State.search 149513 193536 59 3) chunk1484) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 287 D) D)) D) D) (E (J 371 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 405 D) D)) D) D) (E (J 603 D) D)) D) (E (J 947 D) D)) D) D) D)) (E (J 73 (P (P (P (P (P (P (P (P (P D D) (E (J 481 D) D)) D) D) (E (J 781 D) D)) D) (E (J 1479 D) D)) D) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P D D) D) (E (J 799 D) D)) D) D) (E (J 2225 D) D)) D)) D)) D) D) (E (J 89 (P (P (P (P D (E (J 1381 D) D)) D) D) D)) D)) (E (J 95 (P D (E (J 5649 D) D))) D)) D) D) (E (J 115 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1485 : (State.search 2821 3584 47 4).Closed :=
  checkCertificate_sound cert_chunk1485 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1486 : Certificate := (P (P (P (S (State.search 2821 3584 47 4) chunk1485) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 463 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 643 D) D)) D) D) (E (J 1333 D) D)) D) D)) D) D) (E (J 83 (P (P (P (P (P D D) D) (E (J 1903 D) D)) D) D)) D)) (E (J 87 (P (P (P (P D D) D) D) (E (J 6899 D) D))) D)) D) (E (J 93 (P (P D (E (J 4293 D) D)) D)) D)) D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 233 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 955 D) D)) D) D) D)) D) (E (J 85 (P (P (P (P D D) D) (E (J 2249 D) D)) D)) D)) D) D) (E (J 93 (P D D)) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 125 D) D)) (E (J 133 D) D)) D) D) (E (J 181 D) D)) D) D) (E (J 317 D) D)) D) (E (J 827 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1486 : (State.search 2821 3584 41 4).Closed :=
  checkCertificate_sound cert_chunk1486 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1487 : Certificate := (P (P (P (P (P (S (State.search 91 112 41 5) chunk1477) D) (E (P (P (P (P (P (P (P (P (P (P (S (State.search 3367 4256 59 4) chunk1478) D) D) (E (P (P (S (State.search 178451 229824 59 3) chunk1479) D) D) D)) D) D) (E (P (P (P (P (P (S (State.search 158249 204288 59 3) chunk1480) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 407 D) D)) D) D) (E (J 605 D) D)) D) (E (J 951 D) D)) D) D) (E (J 42965 D) D))) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (S (State.search 144781 187264 59 3) chunk1481) D) D) (E (J 85 (P (P (P (P (P (P D (E (J 695 D) D)) D) D) D) (E (J 1925 D) D)) D)) D)) D) D) (E (J 105 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (S (State.search 138047 178752 59 3) chunk1482) D) D) (E (J 93 (P (P (P D D) (E (J 3045 D) D)) D)) D)) D) D) (E (J 121 D) D)) D) (E (J 157 D) D)) D)) D) D)) D) D) (E (P (P (P (P (S (State.search 2821 3584 41 4) chunk1486) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 145 D) D)) D) D) (E (J 185 D) D)) (E (J 207 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 1745 D) D))) D)) D) D) (E (P (P D D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1487 : (State.search 91 112 31 5).Closed :=
  checkCertificate_sound cert_chunk1487 _ (by decide +kernel)

end OddValuation17
