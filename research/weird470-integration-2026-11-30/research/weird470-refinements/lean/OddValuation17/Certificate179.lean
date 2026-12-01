import OddValuation17.Certificate178

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1432 : Certificate := (P (P (P (S (State.search 3059 3840 43 4) chunk1427) (E (P (P (S (State.search 125419 161280 47 3) chunk1429) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 337 D) D)) D) D) D) (E (J 491 D) D)) D) D) (E (J 809 D) D)) D) (E (J 1581 D) D)) D)) D)) D)) D) (E (P (P (P (P (P (P (P (S (State.search 113183 145920 53 3) chunk1431) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 289 D) D)) (E (J 305 D) D)) D) (E (J 343 D) D)) (E (J 367 D) D)) D) (E (J 431 D) D)) D) D) D) (E (J 713 D) D)) D) D) (E (J 1667 D) D)) D)) D)) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 547 D) D)) D) (E (J 663 D) D)) (E (J 747 D) D)) D) (E (J 1021 D) D)) (E (J 1269 D) D)) D) (E (J 2607 D) D)) D)) D)) (E (J 103 (P (P (P (P (P (P (P D D) D) (E (J 1385 D) D)) D) (E (J 2503 D) D)) (E (J 4355 D) D)) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1432 : (State.search 3059 3840 37 4).Closed :=
  checkCertificate_sound cert_chunk1432 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1433 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 157 D) D)) D) D) D) (E (J 185 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 175 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 249 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) D) (E (J 213 D) D)) D) D) D) (E (J 265 D) D)) D) D) (E (J 337 D) D)) D) (E (J 423 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 231 D) D)) D) D) D) (E (J 295 D) D)) D) D) (E (J 387 D) D)) D) (E (J 503 D) D)) D) D) (E (J 1045 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1433 : (State.search 94829 122880 71 3).Closed :=
  checkCertificate_sound cert_chunk1433 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1434 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 94829 122880 71 3) chunk1433) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 287 D) D)) D) D) D) (E (J 391 D) D)) D) D) (E (J 569 D) D)) D) (E (J 865 D) D)) D) D) (E (J 7791 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 335 D) D)) D) (E (J 381 D) D)) (E (J 409 D) D)) D) (E (J 491 D) D)) D) D) D) (E (J 897 D) D)) D) D) (E (J 3201 D) D)) D)) D)) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 383 D) D)) (E (J 409 D) D)) D) (E (J 481 D) D)) (E (J 529 D) D)) D) (E (J 673 D) D)) D) D) D) (E (J 1759 D) D)) D) D)) D)) D) D) (E (J 99 (P (P (P (P (P (P (P D (E (J 955 D) D)) D) (E (J 1379 D) D)) (E (J 1803 D) D)) D) (E (J 5127 D) D)) (E (J 215007 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1434 : (State.search 94829 122880 53 3).Closed :=
  checkCertificate_sound cert_chunk1434 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1435 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 201 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 239 D) D)) D) D) D) (E (J 307 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 251 D) D)) D) (E (J 281 D) D)) D) D) D) (E (J 377 D) D)) D) D) (E (J 543 D) D)) D) D)) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 319 D) D)) (E (J 339 D) D)) D) (E (J 395 D) D)) D) D) D) (E (J 617 D) D)) D) D) (E (J 1227 D) D)) D) (E (J 4721 D) D))) D)) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 363 D) D)) (E (J 391 D) D)) D) (E (J 463 D) D)) D) D) D) (E (J 809 D) D)) D) D) (E (J 2305 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1435 : (State.search 88711 115200 71 3).Closed :=
  checkCertificate_sound cert_chunk1435 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1436 : Certificate := (P (P (P (P (S (State.search 3059 3840 37 4) chunk1432) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (S (State.search 94829 122880 53 3) chunk1434) D) D) (E (J 131 D) D)) D) (E (J 179 D) D)) (E (J 223 D) D)) D) (E (J 531 D) D)) D)) (E (J 35 (P D (E (J 1143 D) D))) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 88711 115200 71 3) chunk1435) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P D (E (J 439 D) D)) D) (E (J 521 D) D)) (E (J 577 D) D)) D) (E (J 755 D) D)) D) D) D) (E (J 2451 D) D)) D)) D)) D) D) (E (J 97 (P (P (P (P (P (P (P D D) (E (J 997 D) D)) (E (J 1199 D) D)) D) (E (J 2111 D) D)) (E (J 3527 D) D)) D)) D)) (E (J 103 (P (P (P (P D D) (E (J 2189 D) D)) (E (J 3487 D) D)) D)) D)) D) D) (E (J 129 D) D)) D) D) (E (J 185 D) D)) D) (E (J 293 D) D)) (E (J 433 D) D)) D)) (E (J 39 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1436 : (State.search 3059 3840 29 4).Closed :=
  checkCertificate_sound cert_chunk1436 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1437 : Certificate := (P (P (P (P (P (P (P (S (State.search 133 160 37 5) chunk1415) D) D) (E (P (P (P (P (S (State.search 4123 5120 41 4) chunk1416) D) (E (P (P (S (State.search 152551 194560 43 3) chunk1417) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 147 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) (E (J 245 D) D)) (E (J 283 D) D)) D) D) (E (J 605 D) D)) D) D)) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (S (State.search 3857 4800 43 4) chunk1418) (E (S (State.search 158137 201600 43 3) chunk1419) D)) D) (E (P (S (State.search 142709 182400 41 3) chunk1421) D) D)) D) D) (E (P (P (S (State.search 119567 153600 37 3) chunk1424) D) D) (E (P (P D D) D) D))) (E (P (P D D) (E (P (P D D) D) D)) D))) D) D) (E (P (P (S (State.search 3059 3840 29 4) chunk1436) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 35 (P (P D D) (E (J 14107 D) D))) D)) (E (J 39 (P D (E (J 2045 D) D))) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1437 : (State.search 133 160 23 5).Closed :=
  checkCertificate_sound cert_chunk1437 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1438 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 153 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 457 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1438 : (State.search 180523 229824 43 3).Closed :=
  checkCertificate_sound cert_chunk1438 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1439 : Certificate := (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 61 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) (E (J 97 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (P D (E D D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 81 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 131 D) D)) D) D) D)) D) D)) (E (S (State.search 180523 229824 43 3) chunk1438) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1439 : (State.search 119 144 37 5).Closed :=
  checkCertificate_sound cert_chunk1439 _ (by decide +kernel)

end OddValuation17
