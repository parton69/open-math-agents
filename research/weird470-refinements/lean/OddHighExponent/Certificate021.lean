import OddHighExponent.Certificate020

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk168 : Certificate := (P (P (P (S (State.search 425 558 103 3) chunk167) (E (J 179 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 365 D) D)) D) (E (J 371 D) D)) (E (J 373 D) D)) D) D) D) D) (E (J 385 D) D)) D) D) (E (J 393 D) D)) D) D) D) D) D) D) (E (J 415 D) D)) D) (E (J 421 D) D)) (E (J 425 D) D)) D) (E (J 433 D) D)) D) D) D) D) D) D) (E (J 465 D) D)) D) D) D) D) (E (J 491 D) D)) (E (J 497 D) D)) D) (E (J 511 D) D)) D) D) (E (J 533 D) D)) (E (J 541 D) D)) D) D) (E (J 567 D) D)) D) D) (E (J 595 D) D)) D) D) (E (J 631 D) D)) D) D) D) D) (E (J 705 D) D)) (E (J 721 D) D)) D) D) (E (J 783 D) D)) D) (E (J 831 D) D)) (E (J 859 D) D)) D) (E (J 921 D) D)) D) D) D) D) D) (E (J 1201 D) D)) D) D) D) D) D) (E (J 1827 D) D)) (E (J 2013 D) D)) D) (E (J 2551 D) D)) (E (J 2957 D) D)) D) D) D) D) (E (J 19869 D) D))) D)) D) (E (J 193 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 391 D) D)) D) (E (J 397 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 411 D) D)) D) D) D) (E (J 421 D) D)) D) D) (E (J 429 D) D)) D) (E (J 435 D) D)) (E (J 439 D) D)) D) D) D) D) (E (J 455 D) D)) D) D) (E (J 467 D) D)) D) D) D) D) D) D) (E (J 497 D) D)) D) (E (J 509 D) D)) (E (J 513 D) D)) D) (E (J 525 D) D)) D) D) D) D) D) D) (E (J 571 D) D)) D) D) D) D) (E (J 613 D) D)) (E (J 623 D) D)) D) (E (J 643 D) D)) D) D) (E (J 679 D) D)) (E (J 691 D) D)) D) D) (E (J 735 D) D)) D) D) (E (J 785 D) D)) D) D) (E (J 847 D) D)) D) D) D) D) (E (J 985 D) D)) (E (J 1019 D) D)) D) D) (E (J 1145 D) D)) D) (E (J 1251 D) D)) (E (J 1315 D) D)) D) (E (J 1467 D) D)) D) D) D) D) D) (E (J 2337 D) D)) D) D) D) D) D) (E (J 6981 D) D)) (E (J 10813 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk168 : (State.search 425 558 97 3).Closed :=
  checkCertificate_sound cert_chunk168 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk169 : Certificate := (P (P (P (P (P (P (P (S (State.search 425 558 97 3) chunk168) D) D) D) (E (J 235 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 571 D) D)) D) (E (J 579 D) D)) D) D) D) (E (J 597 D) D)) D) D) (E (J 613 D) D)) D) (E (J 623 D) D)) D) D) (E (J 639 D) D)) D) D) (E (J 659 D) D)) D) D) D) (E (J 685 D) D)) D) D) (E (J 709 D) D)) D) (E (J 725 D) D)) (E (J 735 D) D)) D) D) D) D) (E (J 783 D) D)) D) D) (E (J 817 D) D)) D) D) D) D) D) D) (E (J 917 D) D)) D) (E (J 953 D) D)) (E (J 971 D) D)) D) (E (J 1013 D) D)) D) D) D) D) D) D) (E (J 1201 D) D)) D) D) D) D) (E (J 1405 D) D)) (E (J 1455 D) D)) D) (E (J 1573 D) D)) D) D) (E (J 1799 D) D)) (E (J 1891 D) D)) D) D) (E (J 2253 D) D)) D) D) (E (J 2813 D) D)) D) D) (E (J 3805 D) D)) D) D) D) D) (E (J 10185 D) D)) (E (J 15721 D) D)) D)) D)) D) D) (E (J 289 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 1005 D) D)) D) D) D) (E (J 1057 D) D)) D) (E (J 1087 D) D)) D) D) D) (E (J 1151 D) D)) D) D) (E (J 1207 D) D)) D) (E (J 1247 D) D)) D) D) (E (J 1317 D) D)) D) D) (E (J 1399 D) D)) D) D) D) (E (J 1527 D) D)) D) D) (E (J 1647 D) D)) D) (E (J 1739 D) D)) (E (J 1791 D) D)) D) D) D) D) (E (J 2113 D) D)) D) D) (E (J 2383 D) D)) D) D) D) D) D) D) (E (J 3491 D) D)) D) (E (J 4059 D) D)) (E (J 4427 D) D)) D) (E (J 5433 D) D)) D) D) D) D) D) D) (E (J 34563 D) D)) D)) (E (J 303 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk169 : (State.search 425 558 83 3).Closed :=
  checkCertificate_sound cert_chunk169 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk170 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 85 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D) D)) D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 77 (P D (E D D))) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 131 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 293 D) (E (J 327 D) D))) D) D) (E (P (P (P (P (P D D) D) (E (J 337 D) D)) D) D) D))) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 209 D) D)) D) D) (E (J 347 D) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk170 : (State.search 125 156 43 4).Closed :=
  checkCertificate_sound cert_chunk170 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk171 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) (E (J 153 D) D)) D) D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 161 D) D)) D) D) (E (J 211 D) D)) (E (J 239 D) D)) D) D) (E (J 435 D) (E (J 513 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 267 D) D)) D) D) (E (J 539 D) D)) D) D) D))) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 153 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 235 D) D)) D) D) (E (J 357 D) D)) (E (J 445 D) D)) D) D) (E (J 2773 D) (E (J 88831 D) D)))) (E (J 53 (P (P (P (P (P D D) (E (J 441 D) D)) (E (J 581 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk171 : (State.search 5125 6552 43 3).Closed :=
  checkCertificate_sound cert_chunk171 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk172 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 119 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 167 D) D)) D) D) (E (J 221 D) D)) (E (J 251 D) D)) D) D) (E (P (P D D) D) D))) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 207 D) D)) (E (J 225 D) D)) D) (E (J 277 D) D)) D) D) (E (J 463 D) D)) (E (J 621 D) D)) D) D)) (E (J 55 (P (P (P D (E (J 583 D) D)) (E (J 855 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk172 : (State.search 4625 5928 47 3).Closed :=
  checkCertificate_sound cert_chunk172 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk173 : Certificate := (E (P (P (P (P (S (State.search 4625 5928 47 3) chunk172) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 221 D) D)) D) (E (J 255 D) D)) D) D) (E (J 347 D) D)) (E (J 401 D) D)) D) (E (J 599 D) D)) D) D) (E (J 4513 D) D))) (E (J 61 (P (P D D) D)) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 195 D) D)) D) D) D) (E (J 237 D) D)) D) D) (E (J 293 D) D)) D) (E (J 357 D) D)) D) D) (E (J 565 D) D)) (E (J 721 D) D)) D) (E (J 1789 D) D)) D)) (E (J 67 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 175 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 263 D) D)) (E (J 307 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P D (E (J 345 D) D)) D) D) (E (J 691 D) D)) (E (J 1111 D) D)) D)) D)) D) (E (J 61 (P (P (P (P D D) (E (J 1045 D) D)) D) D)) D)) (E (J 67 (P D D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk173 : (State.power 125 156 37 1 3).Closed :=
  checkCertificate_sound cert_chunk173 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk174 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 155 D) D)) D) D) (E (J 177 D) D)) D) (E (J 199 D) D)) D) D) (E (J 251 D) D)) (E (J 277 D) D)) D) (E (J 361 D) D)) D) D) (E (J 755 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk174 : (State.search 3875 4992 59 3).Closed :=
  checkCertificate_sound cert_chunk174 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk175 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 3875 4992 59 3) chunk174) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 319 D) D)) D) D) (E (J 477 D) D)) (E (J 583 D) D)) D) (E (J 1131 D) D)) D)) (E (J 63 D) D))) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) (E (J 161 D) D)) (E (J 165 D) D)) D) D) (E (J 173 D) D)) D) (E (J 181 D) D)) D) D) D) D) D) D) (E (J 221 D) D)) D) (E (J 237 D) D)) (E (J 247 D) D)) D) (E (J 271 D) D)) (E (J 287 D) D)) D) (E (J 325 D) D)) D) D) D) (E (J 461 D) D)) D) D) (E (J 733 D) D)) D) (E (J 1317 D) D)) D) D)) (E (J 77 D) D))) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) D) (E (J 183 D) D)) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 241 D) D)) D) D) (E (J 263 D) D)) D) (E (J 281 D) D)) D) D) D) D) D) D) (E (J 385 D) D)) D) (E (J 441 D) D)) (E (J 475 D) D)) D) (E (J 575 D) D)) (E (J 645 D) D)) D) (E (J 873 D) D)) D) D) D) (E (J 4379 D) D))) (E (J 91 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk175 : (State.search 3875 4992 43 3).Closed :=
  checkCertificate_sound cert_chunk175 _ (by decide +kernel)

end OddHighExponent
