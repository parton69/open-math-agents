import OddHighExponent.Certificate053

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk432 : Certificate := (P (P (P (P (P (S (State.search 2635 3456 107 3) chunk431) D) (E (J 145 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 561 D) D)) (E (J 579 D) D)) D) (E (J 615 D) D)) (E (J 637 D) D)) D) D) D) D) (E (J 779 D) D)) (E (J 819 D) D)) D) D) (E (J 973 D) D)) D) D) (E (J 1217 D) D)) D) (E (J 1481 D) D)) D) D) (E (J 2261 D) D)) D) D) (E (J 5241 D) D)) (E (J 9755 D) D)) D)) D)) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 533 D) D)) D) D) D) D) D) (E (J 629 D) D)) (E (J 649 D) D)) D) (E (J 697 D) D)) (E (J 725 D) D)) D) D) D) D) (E (J 915 D) D)) (E (J 971 D) D)) D) D) (E (J 1193 D) D)) D) D) (E (J 1585 D) D)) D) (E (J 2061 D) D)) D) D) (E (J 3969 D) D)) D) D) (E (J 2349567 D) D))) D)) D) (E (J 159 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 681 D) D)) D) D) D) D) D) (E (J 843 D) D)) (E (J 881 D) D)) D) (E (J 971 D) D)) (E (J 1025 D) D)) D) D) D) D) (E (J 1455 D) D)) (E (J 1597 D) D)) D) D) (E (J 2307 D) D)) D) D) (E (J 4409 D) D)) D) (E (J 12395 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk432 : (State.search 2635 3456 97 3).Closed :=
  checkCertificate_sound cert_chunk432 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk433 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 337 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 355 D) D)) (E (J 361 D) D)) D) D) (E (J 389 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 373 D) D)) (E (J 383 D) D)) D) D) (E (J 413 D) D)) D) D) (E (J 451 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 409 D) D)) (E (J 419 D) D)) D) D) (E (J 457 D) D)) D) D) (E (J 505 D) D)) D) (E (J 545 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 457 D) D)) (E (J 469 D) D)) D) D) (E (J 515 D) D)) D) D) (E (J 577 D) D)) D) (E (J 631 D) D)) D) D) (E (J 739 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 475 D) D)) (E (J 489 D) D)) D) D) (E (J 541 D) D)) D) D) (E (J 609 D) D)) D) (E (J 669 D) D)) D) D) (E (J 791 D) D)) D) D) (E (J 989 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 509 D) D)) (E (J 523 D) D)) D) D) D) D) (E (J 615 D) D)) (E (J 641 D) D)) D) D) (E (J 731 D) D)) D) D) (E (J 861 D) D)) D) (E (J 983 D) D)) D) D) (E (J 1277 D) D)) D) D) (E (J 1881 D) D)) (E (J 2257 D) D)) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk433 : (State.search 2465 3240 139 3).Closed :=
  checkCertificate_sound cert_chunk433 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk434 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2465 3240 139 3) chunk433) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 537 D) D)) (E (J 553 D) D)) D) D) D) D) (E (J 659 D) D)) (E (J 685 D) D)) D) D) (E (J 791 D) D)) D) D) (E (J 945 D) D)) D) (E (J 1097 D) D)) D) D) (E (J 1473 D) D)) D) D) (E (J 2341 D) D)) (E (J 2951 D) D)) D) D) D)) D)) D) D) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 611 D) D)) D) (E (J 653 D) D)) (E (J 677 D) D)) D) D) D) D) (E (J 843 D) D)) (E (J 889 D) D)) D) D) (E (J 1073 D) D)) D) D) (E (J 1377 D) D)) D) (E (J 1725 D) D)) D) D) (E (J 2883 D) D)) D) D) (E (J 10497 D) D)) (E (J 143571 D) D))) D)) D) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 691 D) D)) (E (J 717 D) D)) D) (E (J 775 D) D)) (E (J 809 D) D)) D) D) D) D) (E (J 1055 D) D)) (E (J 1127 D) D)) D) D) (E (J 1441 D) D)) D) D) (E (J 2053 D) D)) D) (E (J 2931 D) D)) D) D) (E (J 9247 D) D)) D)) D)) D) D) D) D) D) D) (E (J 181 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 2095 D) D)) (E (J 2343 D) D)) D) (E (J 3105 D) D)) (E (J 3731 D) D)) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk434 : (State.search 2465 3240 113 3).Closed :=
  checkCertificate_sound cert_chunk434 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk435 : Certificate := (P (P (P (P (P (P (P (S (State.search 85 108 43 4) chunk418) (S (State.power 85 108 41 1 3) chunk423)) D) (E (J 45 (P (P (P (P (P (P (P (S (State.search 3145 4104 61 3) chunk428) (E (J 211 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1813 D) D)) D) D) (E (J 2251 D) D)) D) (E (J 2707 D) D)) (E (J 3019 D) D)) D) (E (J 3961 D) D)) D) D) D) D) D)) D)) D) D) (E (J 351 D) (E (J 399 D) D))) D) D) (E (J 2079 D) (E (J 26819 D) D)))) (E (J 47 (P (P (P (P (P (P (P (P (P D D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 467 D) D)) D) D)) D))) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2635 3456 97 3) chunk432) D) D) D) (E (J 187 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 1811 D) D)) D) D) D) D) D) (E (J 3737 D) D)) (E (J 4611 D) D)) D) (E (J 8917 D) D)) (E (J 17193 D) D)) D)) D)) D) D) (E (J 221 (P (P D D) (E (J 340757 D) D))) D)) D) (E (J 257 D) D)) D) D) (E (J 349 D) D)) (E (J 403 D) D)) D) (E (J 609 D) D)) D) D) (E (J 5183 D) D))) (E (J 63 (P (P (P (P D (E (J 683 D) D)) D) (E (J 1583 D) D)) D)) D))) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2465 3240 113 3) chunk434) D) (E (J 191 (P (P (P (P (P (P (P (P (P (P D (E (J 2273 D) D)) D) D) D) D) D) (E (J 6429 D) D)) (E (J 9545 D) D)) D) (E (J 10100841 D) D))) D)) (E (J 199 (P (P (P (P (P (P D (E (J 3703 D) D)) D) D) D) D) D)) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 319 D) D)) D) D) (E (J 429 D) D)) D) (E (J 579 D) D)) D) D) (E (J 1437 D) D)) (E (J 3181 D) D))) (E (J 75 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk435 : (State.search 85 108 29 4).Closed :=
  checkCertificate_sound cert_chunk435 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk436 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 919 D) D)) D)) D) (E (J 71 (P D (E (J 3873 D) D))) D)) D) D) D)) (E (P (P (P (P (P (P D (E (P D (E (J 1849 D) D)) D)) D) (E (J 73 (P D D)) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 85 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 191 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) (E (J 193 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 1113 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 463 D) D)) D) D)) D)) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) D) D) (E (J 213 D) D)) (E (J 231 D) D)) D) (E (J 287 D) D)) D) D) (E (J 495 D) D)) (E (J 681 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk436 : (State.search 1445 1842 37 4).Closed :=
  checkCertificate_sound cert_chunk436 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk437 : Certificate := (P (P (P (P (P (P (S (State.search 5 6 29 5) chunk363) D) D) (E (P (P (S (State.search 115 144 29 4) chunk377) D) D) (E (P (P (S (State.search 2645 3318 29 4) chunk379) D) D) (E (P (P (P D (E (J 35 D) D)) D) D) D)))) D) (E (P (S (State.search 95 120 23 4) chunk404) D) (E (P (P (P (P (P (P (P (P (P (P (S (State.search 1805 2286 41 4) chunk405) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 163 D) D)) D) D) (E (J 267 D) D)) D) (E (J 559 D) D)) (E (J 1483 D) D))) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 163 D) D)) (E (J 173 D) D)) D) (E (J 203 D) D)) D) D) (E (J 291 D) D)) (E (J 345 D) D)) D) D) (E (J 1001 D) D)) D)) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 201 D) D)) D) D) (E (J 253 D) D)) (E (J 281 D) D)) D) (E (J 365 D) D)) D) D) (E (J 781 D) D)) (E (J 1367 D) D)) D)) (E (J 59 D) D))) D) D) (E (J 111 D) (E (J 139 D) D))) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 55 D) D)) D) D) (E (J 113 D) D)) D) D)))) (E (J 19 (P (P (P (P (S (State.search 85 108 29 4) chunk435) D) D) (E (J 175 (P (P (P (P (P (P D D) D) D) (E (J 7527 D) D)) (E (J 13995 D) D)) D)) (E (J 259 D) (E (J 265 D) D)))) D)) (E (J 21 (P (P (P (P (P (P (P (S (State.search 1445 1842 37 4) chunk436) D) D) (E (J 75 (P (P (P (P D (E (J 821 D) D)) D) (E (J 1633 D) D)) D)) (E (J 81 D) D))) (E (J 89 D) (E (J 99 D) D))) D) D) (E (J 419 D) (E (J 1753 D) D)))) (E (J 21 (P (P (P (P (P (P (P D D) D) (E (J 75 D) D)) (E (J 91 D) D)) D) D) (E (J 455 D) D))) (E (J 21 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk437 : (State.search 5 6 17 5).Closed :=
  checkCertificate_sound cert_chunk437 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk438 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 143 D) D)) D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 149 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 163 D) D)) (E (J 165 D) D)) D) D) (E (J 175 D) D)) D) (E (J 183 D) D)) D) D) D) D) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 141 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 181 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 163 D) D)) D) D) D) D) (E (J 177 D) D)) (E (J 179 D) D)) D) D) (E (J 191 D) D)) D) (E (J 201 D) D)) D) D) D) D) D) D) (E (J 249 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk438 : (State.search 65 84 107 4).Closed :=
  checkCertificate_sound cert_chunk438 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk439 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 143 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) (E (J 167 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) (E (J 201 D) D)) D) (E (J 211 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) (E (J 179 D) D)) D) D) D) D) (E (J 195 D) D)) (E (J 199 D) D)) D) D) (E (J 213 D) D)) D) (E (J 225 D) D)) D) D) D) D) D) D) (E (J 289 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) (E (J 223 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) D) (E (J 303 D) D)) D) (E (J 337 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 195 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) (E (J 241 D) D)) D) (E (J 257 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) (E (J 383 D) D)) (E (J 411 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk439 : (State.search 6565 8568 103 3).Closed :=
  checkCertificate_sound cert_chunk439 _ (by decide +kernel)

end OddHighExponent
