import OddValuation17.Certificate144

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1160 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P (P D (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 207 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 249 D) D)) D) D) D) (E (J 323 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 229 D) D)) D) (E (J 249 D) D)) (E (J 261 D) D)) D) (E (J 293 D) D)) D) D) D) (E (J 401 D) D)) D) D) (E (J 591 D) D)) D) D)) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 357 D) D)) D) (E (J 419 D) D)) D) D) D) (E (J 681 D) D)) D) D) (E (J 1503 D) D)) D) (E (J 15899 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1160 : (State.search 76585 99468 73 3).Closed :=
  checkCertificate_sound cert_chunk1160 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1161 : Certificate := (P (P (P (P (P (P (P (S (State.search 76585 99468 73 3) chunk1160) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 319 D) D)) (E (J 337 D) D)) D) (E (J 385 D) D)) (E (J 415 D) D)) D) (E (J 499 D) D)) D) D) D) (E (J 919 D) D)) D) D) (E (J 3509 D) D))) D)) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 381 D) D)) D) (E (J 435 D) D)) (E (J 469 D) D)) D) (E (J 565 D) D)) (E (J 633 D) D)) D) (E (J 851 D) D)) D) D) D) (E (J 3861 D) D)) D)) D)) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P D D) D) (E (J 849 D) D)) D) (E (J 1171 D) D)) (E (J 1461 D) D)) D) (E (J 3077 D) D)) (E (J 7433 D) D))) D)) (E (J 105 (P (P (P (P (P (P D D) D) (E (J 1587 D) D)) D) (E (J 3249 D) D)) (E (J 7255 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1161 : (State.search 76585 99468 59 3).Closed :=
  checkCertificate_sound cert_chunk1161 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1162 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 251 D) D)) (E (J 265 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 293 D) D)) D) (E (J 327 D) D)) (E (J 349 D) D)) D) (E (J 407 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 359 D) D)) (E (J 383 D) D)) D) (E (J 445 D) D)) (E (J 485 D) D)) D) (E (J 605 D) D)) D) D) D) (E (J 1357 D) D)) D) D) D)) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 459 D) D)) (E (J 499 D) D)) D) (E (J 607 D) D)) (E (J 687 D) D)) D) (E (J 951 D) D)) D) D) D) (E (J 7463 D) D))) D)) D) D) (E (J 95 (P (P (P (P (P (P (P (P (P D (E (J 679 D) D)) D) (E (J 871 D) D)) (E (J 1021 D) D)) D) (E (J 1617 D) D)) (E (J 2335 D) D)) D) (E (J 41837 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1162 : (State.search 67915 88416 73 3).Closed :=
  checkCertificate_sound cert_chunk1162 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1163 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 411 D) D)) D)) D) (E (P (P (P (P (P D (E (J 417 D) D)) D) (E (J 491 D) D)) (E (J 543 D) D)) D) D)) D) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P D (E (J 607 D) D)) (E (J 677 D) D)) D) (E (J 897 D) D)) (E (J 1081 D) D)) D) (E (J 1923 D) D)) D) D)) D)) D) D) (E (J 99 (P (P (P (P (P (P (P D (E (J 859 D) D)) D) (E (J 1189 D) D)) (E (J 1489 D) D)) D) (E (J 3207 D) D)) (E (J 8233 D) D))) D)) D) (E (J 105 (P (P (P (P (P D D) (E (J 1783 D) D)) D) (E (J 4189 D) D)) (E (J 14541 D) D))) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1163 : (State.search 62135 81048 61 3).Closed :=
  checkCertificate_sound cert_chunk1163 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1164 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 1445 1842 59 4) chunk1159) D) D) (E (P (P (S (State.search 76585 99468 59 3) chunk1161) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 67915 88416 73 3) chunk1162) (E (J 99 (P (P (P (P (P (P (P (P D D) (E (J 917 D) D)) D) (E (J 1303 D) D)) (E (J 1673 D) D)) D) (E (J 4203 D) D)) (E (J 21045 D) D))) D)) D) (E (J 109 (P (P (P (P D D) D) (E (J 3841 D) D)) D)) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 191 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (S (State.search 62135 81048 61 3) chunk1163) (E (J 193 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 1113 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 593 D) D)) D) (E (J 753 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 687 D) D)) (E (J 779 D) D)) D) (E (J 1083 D) D)) (E (J 1363 D) D)) D) D)) D) D) D) (E (J 101 (P (P (P (P (P D D) (E (J 1865 D) D)) (E (J 2731 D) D)) D) (E (J 149235 D) D))) D)) D) D) (E (J 111 (P (P D D) (E (J 18151 D) D))) D)) D) (E (J 119 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 463 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1164 : (State.search 1445 1842 41 4).Closed :=
  checkCertificate_sound cert_chunk1164 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1165 : Certificate := (P (P (P (P (P (P (S (State.search 1445 1842 41 4) chunk1164) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 175 D) D)) D) D) (E (J 213 D) D)) (E (J 231 D) D)) D) (E (J 287 D) D)) D) D) (E (J 495 D) D)) (E (J 681 D) D)) D) D)) (E (J 55 D) D))) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 299 D) D)) D) (E (J 339 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 821 D) D)) D) (E (J 1633 D) D)) D)) (E (J 81 D) D))) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 447 D) D)) D) (E (J 523 D) D)) (E (J 575 D) D)) D) (E (J 725 D) D)) (E (J 841 D) D)) D) (E (J 1279 D) D)) D) D) D)) (E (J 99 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1165 : (State.search 1445 1842 29 4).Closed :=
  checkCertificate_sound cert_chunk1165 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1166 : Certificate := (P (P (P (P (P (P (S (State.search 5 6 29 5) chunk957) D) D) (E (P (P (S (State.search 115 144 29 4) chunk993) D) D) (E (P (P (S (State.search 2645 3318 29 4) chunk1007) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 33 (P (P (P (P D (E (J 195 D) D)) D) (E (J 399 D) D)) D)) D)) (E (J 35 (P (P (P (P D (E (J 247 D) D)) (E (J 341 D) D)) D) (E (J 2917 D) D))) D)) D) D) D)))) D) (E (P (P (P (P (P (P (P (P (S (State.search 95 120 37 4) chunk1034) D) D) (S (State.power 95 120 31 1 3) chunk1045)) (S (State.power 95 120 29 1 3) chunk1058)) D) D) (E (J 85 (P (S (State.search 2185 2880 89 3) chunk1067) D)) (E (J 101 (P (P (P D (E (J 2529 D) D)) D) (E (J 27971 D) D))) (E (J 103 D) D)))) D) (S (State.power 5 6 19 2 4) chunk1082))) (E (J 19 (P (S (State.search 85 108 23 4) chunk1154) D)) (E (J 21 (P (P (P (S (State.search 1445 1842 29 4) chunk1165) D) D) (E (J 419 D) (E (J 1753 D) D)))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 45 (P (P D D) (E (J 1417 D) D))) D)) (E (J 47 (P D D)) D)) D) (E (J 53 D) D)) D) D) (E (J 75 D) D)) (E (J 91 D) D)) D) D) (E (J 455 D) (E (J 2641 D) D)))) (E (J 21 (P D (E (J 457 D) D))) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1166 : (State.search 5 6 17 5).Closed :=
  checkCertificate_sound cert_chunk1166 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1167 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 141 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 181 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) D) D) (E (J 177 D) D)) (E (J 179 D) D)) D) D) (E (J 191 D) D)) D) (E (J 201 D) D)) D) D) D) D) D) D) (E (J 249 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1167 : (State.search 6955 9072 109 3).Closed :=
  checkCertificate_sound cert_chunk1167 _ (by decide +kernel)

end OddValuation17
