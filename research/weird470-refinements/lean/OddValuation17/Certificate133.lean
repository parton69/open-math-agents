import OddValuation17.Certificate132

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1064 : Certificate := (P (P (P (P (P (S (State.search 2185 2880 167 3) chunk1063) D) (E (J 183 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 559 D) D)) D) D) (E (J 585 D) D)) (E (J 595 D) D)) D) D) (E (J 625 D) D)) D) D) (E (J 663 D) D)) D) D) (E (J 707 D) D)) D) D) D) D) (E (J 799 D) D)) (E (J 821 D) D)) D) D) (E (J 901 D) D)) D) (E (J 967 D) D)) (E (J 1003 D) D)) D) (E (J 1089 D) D)) D) D) D) D) D) (E (J 1507 D) D)) D) D) D) D) D) (E (J 2639 D) D)) (E (J 3047 D) D)) D) (E (J 4475 D) D)) (E (J 5901 D) D)) D) D) D)) D)) D) D) (E (J 193 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 623 D) D)) D) (E (J 643 D) D)) D) D) (E (J 677 D) D)) (E (J 691 D) D)) D) D) (E (J 733 D) D)) D) D) (E (J 783 D) D)) D) D) (E (J 845 D) D)) D) D) D) D) (E (J 983 D) D)) (E (J 1017 D) D)) D) D) (E (J 1141 D) D)) D) (E (J 1247 D) D)) (E (J 1311 D) D)) D) (E (J 1461 D) D)) D) D) D) D) D) (E (J 2323 D) D)) D) D) D) D) D) (E (J 6857 D) D)) (E (J 10517 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1064 : (State.search 2185 2880 157 3).Closed :=
  checkCertificate_sound cert_chunk1064 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1065 : Certificate := (P (P (P (P (S (State.search 2185 2880 157 3) chunk1064) D) D) (E (J 203 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 725 D) D)) (E (J 737 D) D)) D) (E (J 767 D) D)) D) D) (E (J 817 D) D)) (E (J 835 D) D)) D) D) (E (J 899 D) D)) D) D) (E (J 977 D) D)) D) D) (E (J 1073 D) D)) D) D) D) D) (E (J 1305 D) D)) (E (J 1367 D) D)) D) D) (E (J 1601 D) D)) D) (E (J 1819 D) D)) (E (J 1955 D) D)) D) (E (J 2311 D) D)) D) D) D) D) D) (E (J 5593 D) D)) D) D) D)) D)) (E (J 207 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 773 D) D)) (E (J 789 D) D)) D) (E (J 823 D) D)) D) D) (E (J 881 D) D)) (E (J 901 D) D)) D) D) (E (J 977 D) D)) D) D) (E (J 1069 D) D)) D) D) (E (J 1187 D) D)) D) D) D) D) (E (J 1475 D) D)) (E (J 1555 D) D)) D) D) (E (J 1865 D) D)) D) (E (J 2167 D) D)) (E (J 2363 D) D)) D) (E (J 2903 D) D)) D) D) D) D) D) (E (J 11051 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1065 : (State.search 2185 2880 149 3).Closed :=
  checkCertificate_sound cert_chunk1065 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1066 : Certificate := (P (P (P (P (P (P (S (State.search 2185 2880 149 3) chunk1065) D) D) D) D) (E (J 229 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 1231 D) D)) (E (J 1271 D) D)) D) (E (J 1359 D) D)) D) D) (E (J 1525 D) D)) (E (J 1591 D) D)) D) D) (E (J 1837 D) D)) D) D) (E (J 2195 D) D)) D) D) (E (J 2755 D) D)) D) D) D) D) (E (J 5041 D) D)) (E (J 6107 D) D)) D) D) (E (J 17711 D) D)) D)) D)) (E (J 235 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1207 D) D)) D) D) D) D) (E (J 1413 D) D)) (E (J 1465 D) D)) D) (E (J 1583 D) D)) D) D) (E (J 1813 D) D)) (E (J 1907 D) D)) D) D) (E (J 2273 D) D)) D) D) (E (J 2845 D) D)) D) D) (E (J 3865 D) D)) D) D) D) D) (E (J 10631 D) D)) (E (J 16811 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1066 : (State.search 2185 2880 137 3).Closed :=
  checkCertificate_sound cert_chunk1066 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1067 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2185 2880 137 3) chunk1066) D) D) (E (J 255 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 2017 D) D)) D) D) D) D) (E (J 2661 D) D)) (E (J 2851 D) D)) D) (E (J 3339 D) D)) D) D) (E (J 4549 D) D)) (E (J 5197 D) D)) D) D) (E (J 9263 D) D)) D) D) (E (J 51241 D) D))) D)) D) (E (J 271 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 3887 D) D)) D) D) D) D) (E (J 7293 D) D)) (E (J 8925 D) D)) D) (E (J 16439 D) D)) D) D)) D)) D) D) D) D) D) D) (E (J 369 D) D)) D) (E (J 419 D) D)) (E (J 451 D) D)) D) (E (J 541 D) D)) (E (J 603 D) D)) D) (E (J 797 D) D)) D) D) D) (E (J 2989 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1067 : (State.search 2185 2880 89 3).Closed :=
  checkCertificate_sound cert_chunk1067 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1068 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 93 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 (P D (E D D))) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) (E (J 157 D) D)) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1068 : (State.search 1805 2286 61 4).Closed :=
  checkCertificate_sound cert_chunk1068 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1069 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 155 D) D)) D) (E (J 173 D) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) (E (J 281 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1069 : (State.search 106495 137160 61 3).Closed :=
  checkCertificate_sound cert_chunk1069 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1070 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 121 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 151 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 187 D) D)) D) D) (E (J 231 D) D)) (E (J 253 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1070 : (State.search 95665 123444 67 3).Closed :=
  checkCertificate_sound cert_chunk1070 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1071 : Certificate := (P (P (P (P (S (State.search 1805 2286 61 4) chunk1068) (E (S (State.search 106495 137160 61 3) chunk1069) D)) D) D) (E (P (P (P (P (P (P (S (State.search 95665 123444 67 3) chunk1070) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 221 D) D)) D) (E (J 255 D) D)) D) D) (E (J 347 D) D)) (E (J 399 D) D)) D) (E (J 597 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 209 D) D)) D) D) (E (J 251 D) D)) D) (E (J 297 D) D)) D) D) (E (J 427 D) D)) (E (J 511 D) D)) D) (E (J 889 D) D)) D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1071 : (State.search 1805 2286 53 4).Closed :=
  checkCertificate_sound cert_chunk1071 _ (by decide +kernel)

end OddValuation17
