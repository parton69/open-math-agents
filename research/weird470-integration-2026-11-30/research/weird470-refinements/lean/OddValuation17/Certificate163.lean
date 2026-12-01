import OddValuation17.Certificate162

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1304 : Certificate := (P (P (P (P (P (P (S (State.search 43475 56544 73 3) chunk1303) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 307 D) D)) D) (E (J 331 D) D)) D) D) D) D) D) D) (E (J 487 D) D)) D) (E (J 577 D) D)) (E (J 641 D) D)) D) (E (J 833 D) D)) (E (J 989 D) D)) D) (E (J 1649 D) D)) D) D)) D)) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 361 D) D)) D) D) (E (J 411 D) D)) D) (E (J 455 D) D)) D) D) D) D) D) D) (E (J 817 D) D)) D) (E (J 1109 D) D)) (E (J 1367 D) D)) D) (E (J 2687 D) D)) (E (J 5505 D) D))) D)) D) D) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 703 D) D)) (E (J 759 D) D)) D) D) (E (J 1015 D) D)) D) (E (J 1341 D) D)) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1304 : (State.search 43475 56544 61 3).Closed :=
  checkCertificate_sound cert_chunk1304 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1305 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D D) D) D) (E (J 201 D) D)) D) D)) (E (P (P (P (P (P (P D D) D) D) (E (J 207 D) D)) D) (E (J 223 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 253 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 235 D) D)) D) (E (J 255 D) D)) (E (J 265 D) D)) D) (E (J 293 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 259 D) D)) D) (E (J 283 D) D)) (E (J 297 D) D)) D) (E (J 333 D) D)) (E (J 357 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 257 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) (E (J 383 D) D)) (E (J 409 D) D)) D) (E (J 481 D) D)) (E (J 529 D) D)) D) (E (J 673 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1305 : (State.search 39775 51832 89 3).Closed :=
  checkCertificate_sound cert_chunk1305 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1306 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 39775 51832 89 3) chunk1305) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 299 D) D)) D) (E (J 323 D) D)) D) D) D) D) D) D) (E (J 469 D) D)) D) (E (J 553 D) D)) (E (J 611 D) D)) D) (E (J 783 D) D)) (E (J 921 D) D)) D) (E (J 1469 D) D)) D) D) D)) D)) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 365 D) D)) D) (E (J 401 D) D)) D) D) D) D) D) D) (E (J 655 D) D)) D) (E (J 831 D) D)) (E (J 969 D) D)) D) (E (J 1487 D) D)) (E (J 2075 D) D)) D) (E (J 12877 D) D))) D)) D) D) (E (J 105 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 491 D) D)) D) D) (E (J 587 D) D)) D) (E (J 683 D) D)) D) D) D) D) D) D) (E (J 2013 D) D)) D) (E (J 5721 D) D)) (E (J 204475 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1306 : (State.search 39775 51832 73 3).Closed :=
  checkCertificate_sound cert_chunk1306 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1307 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 925 1178 59 4) chunk1298) D) D) (E (P (P (S (State.search 49025 63612 59 3) chunk1301) D) D) D)) D) D) (E (P (P (P (P (P (P (S (State.search 43475 56544 61 3) chunk1304) (E (J 123 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1145 D) D)) (E (J 1299 D) D)) D) D) (E (J 2287 D) D)) D) (E (J 5031 D) D)) D)) D)) D) D) (E (J 161 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 39775 51832 73 3) chunk1306) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 605 D) D)) D) D) (E (J 755 D) D)) D) (E (J 923 D) D)) D) D) D) D) D) D) (E (J 8615 D) D))) D)) D) (E (J 121 (P (P (P (P (P (P (P (P (P (P D D) (E (J 1075 D) D)) (E (J 1211 D) D)) D) D) (E (J 2027 D) D)) D) (E (J 3927 D) D)) D) D)) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 537 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1307 : (State.search 925 1178 43 4).Closed :=
  checkCertificate_sound cert_chunk1307 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1308 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D D) D) D) D)) D) (E (P (P (P (P (P (P D D) D) D) D) (E (J 259 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) D) D) D) (E (J 271 D) D)) D) (E (J 297 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 299 D) D)) D) (E (J 331 D) D)) (E (J 351 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 317 D) D)) D) (E (J 355 D) D)) (E (J 377 D) D)) D) (E (J 437 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 365 D) D)) D) (E (J 413 D) D)) (E (J 445 D) D)) D) (E (J 529 D) D)) (E (J 589 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1308 : (State.search 37925 49476 97 3).Closed :=
  checkCertificate_sound cert_chunk1308 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1309 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 37925 49476 97 3) chunk1308) D) D) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 359 D) D)) D) D) D) D) D) D) (E (J 549 D) D)) D) (E (J 667 D) D)) (E (J 751 D) D)) D) (E (J 1031 D) D)) (E (J 1283 D) D)) D) (E (J 2665 D) D)) D)) D)) D) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 449 D) D)) D) (E (J 503 D) D)) D) D) D) D) D) D) (E (J 981 D) D)) D) (E (J 1435 D) D)) (E (J 1899 D) D)) D) (E (J 5995 D) D))) D)) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 617 D) D)) D) (E (J 723 D) D)) D) D) D) D) D) D) (E (J 2407 D) D)) D) (E (J 10679 D) D))) D)) D) D) (E (J 121 (P (P (P (P (P (P (P (P (P D (E (J 969 D) D)) (E (J 1079 D) D)) D) D) (E (J 1681 D) D)) D) (E (J 2807 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1309 : (State.search 37925 49476 73 3).Closed :=
  checkCertificate_sound cert_chunk1309 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1310 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P D (E (P D (E (J 75 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (S (State.search 1325 1674 59 4) chunk1262) D) D) D)) D) D) (E (P (P (P (P (P (P (S (State.search 1175 1488 61 4) chunk1263) (E (S (State.search 69325 89280 61 3) chunk1264) D)) D) D) (E (P (P (S (State.search 62275 80352 59 3) chunk1266) D) D) D)) D) D) D)) D) (E (P (S (State.search 1075 1364 47 4) chunk1277) D) D)) (E (S (State.search 1025 1302 43 4) chunk1291) D)) D) (E (P (P (S (State.search 925 1178 43 4) chunk1307) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 37925 49476 73 3) chunk1309) (E (J 127 (P (P (P (P (P (P D (E (J 1537 D) D)) (E (J 1831 D) D)) D) D) (E (J 4671 D) D)) D)) D)) D) (E (J 141 (P D D)) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 1329 D) D))) (E (J 45 D) D))) D) (E (P (P (P D (E (P D D) D)) (E (J 45 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1310 : (State.search 25 31 37 5).Closed :=
  checkCertificate_sound cert_chunk1310 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1311 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (P (P D (E (J 105 D) D)) D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 107 D) D)) D)) D) (E (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 115 D) D)) D)) D) (E (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) D) D) D) (E (J 195 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1311 : (State.search 775 992 79 4).Closed :=
  checkCertificate_sound cert_chunk1311 _ (by decide +kernel)

end OddValuation17
